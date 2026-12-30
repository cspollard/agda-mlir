{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The index tensor: iota s n : 𝟙 ⇒ Tsr (ι n) s, the global element
-- k ↦ k (as a literal of s: fromℕ, so meaningful in any semiring).
--
-- Every linalg op is natural in positions (maps read through index
-- maps, bodies see values only), so from constants they make only
-- constant tensors: iota is the one tensor that knows where it is.
-- Argmax needs it (NN.Argmax).  It is a signature of its own, so the
-- linalg modules (fusion, laws, decidable equality) are unchanged.
--
-- Emitted as a linalg.generic with no inputs whose body reads
-- linalg.index 0.
--
-- Also here, as linalg's bodies have one scalar type: the elementwise
-- conversion of a tensor of unsigned integers to floats,
--
--   uitofpᵀ s t Z : Tsr Z s ⇒ Tsr Z t     (s a word type, t a float)
--
-- the pointwise BitOps.uitofpᵇ (a parallel generic whose body is
-- arith.uitofp).  Like iota it has derivative 0.
--
-- Also position-aware, the two ops that let data choose positions
-- (shuffling a training set, NN.Random.permutation):
--
--   scalarᵀ s : S s ⇒ Tsr 𝟏 s       (s a word type; tensor.from_elements)
--
-- a scalar (a loop index, cast) as a rank-0 tensor, derivative 0; and
-- the data-dependent gather
--
--   gather s t n Y Z : Tsr (ι (suc n) ⊗ Z) s × Tsr Y t ⇒ Tsr (Y ⊗ Z) s
--   out (y , z) = x (clampᵇ t n (idx y) , z)
--
-- for an index tensor idx of a word type t.  Every other index map is
-- affine; this one reads a position from data.  Integer scalars are
-- abstract semirings in the semantics, so reading one as a position
-- cannot be defined there: it is BitOps.clampᵇ, lawless like the bit
-- operations.  The oracle and the emitted code clamp out-of-range
-- indices to n (unsigned, so negative i32 values clamp to n too):
-- MLIR's tensor.extract out of range is undefined, so the emitted body
-- clamps explicitly (PLAN.md §1.8).  Emitted as a parallel
-- linalg.generic over Y ⊗ Z that reads idx through the projection to Y
-- and reads x with tensor.extract at (min (idx, n), z).  Its reverse
-- derivative (a scatter-add) has no primal generator: grad reports none
-- (AD.Full.Lin.Eval), so gather belongs outside differentiated code.
------------------------------------------------------------------------

module Signature.Iota where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Fin.Base using (Fin; toℕ; _↑ˡ_; _↑ʳ_; splitAt; cast)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; suc; _+_; _≡ᵇ_)
open import Data.Nat.Properties as ℕ using (≡ᵇ⇒≡; ≡⇒≡ᵇ)
open import Data.String.Base using (String) renaming (_++_ to _<>_)
open import Data.Bool.Base using (_∧_; if_then_else_) renaming (T to True)
open import Linear.Index using (Prod; rank; idⁱ; affineMap; 𝟏; _⊗_; π₁ⁱ; ⌜_⌝)
open import Linear.Prod using (dimsᴾ)
open import Linear.Shape using (size)
open import Linear.Shape.Flat using (toFin; fromFin)
open import Signature.Arith using (isWord; isFloat; S; literal)
import Linear.Einsum.Base
open import Data.Nat.Show using () renaming (show to showℕ)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Signature.Real using (BitOps)

open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Linear.Index using (ι)
open import Signature.Linalg using (Tsr; TTy)
open import Codegen.Emit using (PrintGen; showScalar; showTy)
open import Data.Maybe.Base using (just; nothing; _>>=_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)
open import Syntax.DecEq using (Dec₂; yes!; ⌊_⌋; _≟ˢ_; _≟ᴾ_)

-- Position map for slice/pad along dim 0: [0, m) -> [lo, lo + m) inside lo + (m + hi).
sliceIx : ∀ lo m hi → Fin m → Fin (lo + (m + hi))
sliceIx lo m hi i = lo ↑ʳ (i ↑ˡ hi)

-- Symmetry of the decidable size-equality witness for reshape.
sizeEqSym : ∀ S T → True (size ⌜ S ⌝ ≡ᵇ size ⌜ T ⌝) → True (size ⌜ T ⌝ ≡ᵇ size ⌜ S ⌝)
sizeEqSym S T eq = ≡⇒≡ᵇ (size ⌜ T ⌝) (size ⌜ S ⌝) (sym (≡ᵇ⇒≡ (size ⌜ S ⌝) (size ⌜ T ⌝) eq))

-- Position bijection for reshape: Pos T -> Pos S.
reshapeIx : ∀ S T → .(True (size ⌜ S ⌝ ≡ᵇ size ⌜ T ⌝)) →
            Linear.Index.P T → Linear.Index.P S
reshapeIx S T eq t = fromFin ⌜ S ⌝ (cast (sym (≡ᵇ⇒≡ (size ⌜ S ⌝) (size ⌜ T ⌝) eq)) (toFin ⌜ T ⌝ t))

open import Level using (Level)

-- Element lookup for concat along dim 0.
concatPick : ∀ {a} {A : Set a} {m n Z} → (Linear.Index.P (ι m ⊗ Z) → A) → (Linear.Index.P (ι n ⊗ Z) → A) →
             Fin m ⊎ Fin n → Linear.Index.P Z → A
concatPick x _ (inj₁ a) z = x (a , z)
concatPick _ y (inj₂ b) z = y (b , z)

data Iota : Sig where
  iota    : (s : Scalar) (n : ℕ) → Iota 𝟙 (Tsr (ι n) s)
  uitofpᵀ : (s t : Scalar) (Z : Prod) → .{True (isWord s ∧ isFloat t)} → Iota (Tsr Z s) (Tsr Z t)
  scalarᵀ : (s : Scalar) → .{True (isWord s)} → Iota (S s) (Tsr 𝟏 s)
  gather  : (s t : Scalar) (n : ℕ) (Y Z : Prod) → .{True (isWord t)} →
            Iota (Tsr (ι (suc n) ⊗ Z) s × Tsr Y t) (Tsr (Y ⊗ Z) s)
  -- Data-dependent scatter-add (transpose of gather):
  --   out (k , z) = Σ_{y : clampᵇ t n (idx y) = k} v (y , z).
  scatterAdd : (s t : Scalar) (n : ℕ) (Y Z : Prod) → .{True (isWord t)} →
               Iota (Tsr (Y ⊗ Z) s × Tsr Y t) (Tsr (ι (suc n) ⊗ Z) s)
  -- Structural tensor ops along dim 0 (and general static reshape):
  slice   : (s : Scalar) (lo m hi : ℕ) (Z : Prod) →
            Iota (Tsr (ι (lo + (m + hi)) ⊗ Z) s) (Tsr (ι m ⊗ Z) s)
  pad     : (s : Scalar) (lo m hi : ℕ) (Z : Prod) →
            Iota (Tsr (ι m ⊗ Z) s) (Tsr (ι (lo + (m + hi)) ⊗ Z) s)
  concat  : (s : Scalar) (m n : ℕ) (Z : Prod) →
            Iota (Tsr (ι m ⊗ Z) s × Tsr (ι n ⊗ Z) s) (Tsr (ι (m + n) ⊗ Z) s)
  reshape : (s : Scalar) (S T : Prod) → .{True (size ⌜ S ⌝ ≡ᵇ size ⌜ T ⌝)} →
            Iota (Tsr S s) (Tsr T s)

eqIota : Dec₂ Iota
eqIota (iota s m) (iota t n) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → ⌊ m ℕ.≟ n ⌋ >>= λ { refl → yes! } }
eqIota (uitofpᵀ s t Z) (uitofpᵀ s′ t′ Z′) =
  ⌊ s ≟ˢ s′ ⌋ >>= λ { refl → ⌊ t ≟ˢ t′ ⌋ >>= λ { refl → ⌊ Z ≟ᴾ Z′ ⌋ >>= λ { refl → yes! } } }
eqIota (scalarᵀ s) (scalarᵀ t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqIota (gather s t n Y Z) (gather s′ t′ n′ Y′ Z′) =
  ⌊ s ≟ˢ s′ ⌋ >>= λ { refl → ⌊ t ≟ˢ t′ ⌋ >>= λ { refl → ⌊ n ℕ.≟ n′ ⌋ >>= λ { refl →
  ⌊ Y ≟ᴾ Y′ ⌋ >>= λ { refl → ⌊ Z ≟ᴾ Z′ ⌋ >>= λ { refl → yes! } } } } }
eqIota (scatterAdd s t n Y Z) (scatterAdd s′ t′ n′ Y′ Z′) =
  ⌊ s ≟ˢ s′ ⌋ >>= λ { refl → ⌊ t ≟ˢ t′ ⌋ >>= λ { refl → ⌊ n ℕ.≟ n′ ⌋ >>= λ { refl →
  ⌊ Y ≟ᴾ Y′ ⌋ >>= λ { refl → ⌊ Z ≟ᴾ Z′ ⌋ >>= λ { refl → yes! } } } } }
eqIota (slice s lo m hi Z) (slice s′ lo′ m′ hi′ Z′) =
  ⌊ s ≟ˢ s′ ⌋ >>= λ { refl → ⌊ lo ℕ.≟ lo′ ⌋ >>= λ { refl → ⌊ m ℕ.≟ m′ ⌋ >>= λ { refl →
  ⌊ hi ℕ.≟ hi′ ⌋ >>= λ { refl → ⌊ Z ≟ᴾ Z′ ⌋ >>= λ { refl → yes! } } } } }
eqIota (pad s lo m hi Z) (pad s′ lo′ m′ hi′ Z′) =
  ⌊ s ≟ˢ s′ ⌋ >>= λ { refl → ⌊ lo ℕ.≟ lo′ ⌋ >>= λ { refl → ⌊ m ℕ.≟ m′ ⌋ >>= λ { refl →
  ⌊ hi ℕ.≟ hi′ ⌋ >>= λ { refl → ⌊ Z ≟ᴾ Z′ ⌋ >>= λ { refl → yes! } } } } }
eqIota (concat s m n Z) (concat s′ m′ n′ Z′) =
  ⌊ s ≟ˢ s′ ⌋ >>= λ { refl → ⌊ m ℕ.≟ m′ ⌋ >>= λ { refl → ⌊ n ℕ.≟ n′ ⌋ >>= λ { refl →
  ⌊ Z ≟ᴾ Z′ ⌋ >>= λ { refl → yes! } } } }
eqIota (reshape s S T) (reshape s′ S′ T′) =
  ⌊ s ≟ˢ s′ ⌋ >>= λ { refl → ⌊ S ≟ᴾ S′ ⌋ >>= λ { refl → ⌊ T ≟ᴾ T′ ⌋ >>= λ { refl → yes! } } }
eqIota _ _ = nothing

module Reference {c ℓ} (R : Scalar → RawSemiring c ℓ) (bits : BitOps R) where
  open import Semantics.Reference R using (RefCC; ⟦_⟧ᵀ; fromℕ)
  open import Syntax.Free.Universal Iota RefCC ⟦_⟧ᵀ public
    using (Gens; ⟦_⟧ₒ; module Interpret)

  ⟦_⟧ᴳ : Gens
  ⟦ iota s n ⟧ᴳ _ k = fromℕ s (toℕ k)
  ⟦ uitofpᵀ s t Z ⟧ᴳ x p = BitOps.uitofpᵇ bits s t (x p)
  ⟦ scalarᵀ s ⟧ᴳ x _ = x
  ⟦ gather s t n Y Z ⟧ᴳ (x , i) (y , z) = x (BitOps.clampᵇ bits t n (i y) , z)
  ⟦ scatterAdd s t n Y Z ⟧ᴳ (v , i) =
    Linear.Einsum.Base.scatterᶠ (R s) (λ { (y , z) → BitOps.clampᵇ bits t n (i y) , z }) v
  ⟦ slice s lo m hi Z ⟧ᴳ x (i , z) = x (sliceIx lo m hi i , z)
  ⟦ pad s lo m hi Z ⟧ᴳ x =
    Linear.Einsum.Base.scatterᶠ (R s) (λ { (i , z) → sliceIx lo m hi i , z }) x
  ⟦ concat s m n Z ⟧ᴳ (x , y) (i , z) = concatPick x y (splitAt m i) z
  ⟦ reshape s S T {eq} ⟧ᴳ x t = x (reshapeIx S T eq t)

  open Interpret ⟦_⟧ᴳ public

private
  -- r_v, the index r_i as a value of s.
  convert : Scalar → (r : String) → List String
  convert index r = (r <> "_v = arith.addi " <> r <> "_i, " <> r <> "_z : index") ∷ []
  convert f32   r = (r <> "_j = arith.index_cast " <> r <> "_i : index to i64")
                    ∷ (r <> "_v = arith.uitofp " <> r <> "_j : i64 to f32") ∷ []
  convert f64   r = (r <> "_j = arith.index_cast " <> r <> "_i : index to i64")
                    ∷ (r <> "_v = arith.uitofp " <> r <> "_j : i64 to f64") ∷ []
  convert s     r = (r <> "_v = arith.index_cast " <> r <> "_i : index to " <> showScalar s) ∷ []

printIota : PrintGen Iota
printIota (iota s n) _ (‵ r) =
  (r <> "_init = tensor.empty() : " <> tO)
  ∷ (r <> " = linalg.generic {indexing_maps = [affine_map<(d0) -> (d0)>], iterator_types = [\"parallel\"]} outs("
       <> r <> "_init : " <> tO <> ") {")
  ∷ ("^bb0(" <> r <> "_c: " <> sc <> "):")
  ∷ ("  " <> r <> "_i = linalg.index 0 : index")
  ∷ ("  " <> r <> "_z = arith.constant 0 : index")
  ∷ indent (convert s r)
  Data.List.Base.++ (("  linalg.yield " <> r <> "_v : " <> sc) ∷ ("} -> " <> tO) ∷ [])
  where
    import Data.List.Base
    sc = showScalar s
    tO = showTy (TTy (ι n) s)
    indent : List String → List String
    indent = Data.List.Base.map ("  " <>_)
printIota (uitofpᵀ s t Z) (‵ x) (‵ r) =
  (r <> "_init = tensor.empty() : " <> tO)
  ∷ (r <> " = linalg.generic {indexing_maps = [" <> m <> ", " <> m <> "], iterator_types = ["
       <> intersperse ", " (Data.List.Base.map (λ _ → "\"parallel\"") (upTo (rank Z)))
       <> "]} ins(" <> x <> " : " <> tI <> ") outs(" <> r <> "_init : " <> tO <> ") {")
  ∷ ("^bb0(" <> r <> "_a: " <> showScalar s <> ", " <> r <> "_c: " <> showScalar t <> "):")
  ∷ ("  " <> r <> "_v = arith.uitofp " <> r <> "_a : " <> showScalar s <> " to " <> showScalar t)
  ∷ ("  linalg.yield " <> r <> "_v : " <> showScalar t)
  ∷ ("} -> " <> tO) ∷ []
  where
    import Data.List.Base
    open import Data.List.Base using (upTo)
    open import Data.String.Base using (intersperse)
    m  = affineMap (idⁱ Z)
    tI = showTy (TTy Z s)
    tO = showTy (TTy Z t)
printIota (scalarᵀ s) (‵ x) (‵ r) =
  (r <> " = tensor.from_elements " <> x <> " : " <> showTy (TTy 𝟏 s)) ∷ []
printIota (gather s t n Y Z) (‵ x , ‵ i) (‵ r) =
  (r <> "_init = tensor.empty() : " <> tO)
  ∷ (r <> " = linalg.generic {indexing_maps = [" <> affineMap (π₁ⁱ {Y} {Z}) <> ", " <> affineMap (idⁱ (Y ⊗ Z))
       <> "], iterator_types = [" <> intersperse ", " (Data.List.Base.map (λ _ → "\"parallel\"") (upTo (rank Y + rank Z)))
       <> "]} ins(" <> i <> " : " <> showTy (TTy Y t) <> ") outs(" <> r <> "_init : " <> tO <> ") {")
  ∷ ("^bb0(" <> r <> "_a: " <> showScalar t <> ", " <> r <> "_c: " <> showScalar s <> "):")
  ∷ ("  " <> r <> "_u = arith.index_castui " <> r <> "_a : " <> showScalar t <> " to index")
  ∷ ("  " <> r <> "_n = arith.constant " <> showℕ n <> " : index")
  ∷ ("  " <> r <> "_j = arith.minui " <> r <> "_u, " <> r <> "_n : index")
  ∷ Data.List.Base.map (λ k → "  " <> r <> "_d" <> showℕ k <> " = linalg.index " <> showℕ (rank Y + k) <> " : index") zs
  Data.List.Base.++
  ( ("  " <> r <> "_v = tensor.extract " <> x <> "[" <> intersperse ", " ((r <> "_j") ∷ Data.List.Base.map (λ k → r <> "_d" <> showℕ k) zs)
       <> "] : " <> showTy (TTy (ι (suc n) ⊗ Z) s))
  ∷ ("  linalg.yield " <> r <> "_v : " <> showScalar s)
  ∷ ("} -> " <> tO) ∷ [])
  where
    import Data.List.Base
    open import Data.List.Base using (upTo)
    open import Data.String.Base using (intersperse)
    tO = showTy (TTy (Y ⊗ Z) s)
    zs = upTo (rank Z)
printIota (scatterAdd s t n Y Z) (‵ v , ‵ i) (‵ r) =
  (r <> "_init = tensor.empty() : " <> tO)
  ∷ (r <> "_zero = arith.constant " <> literal s 0 <> " : " <> sc)
  ∷ (r <> "_fill = linalg.fill ins(" <> r <> "_zero : " <> sc <> ") outs(" <> r <> "_init : " <> tO <> ") -> " <> tO)
  ∷ foldLoops (dimsᴾ Y List.++ dimsᴾ Z) 0 r (r <> "_fill") []
  where
    import Data.List.Base as List
    open import Data.String.Base using (intersperse)
    sc = showScalar s
    tc = showScalar t
    tO = showTy (TTy (ι (suc n) ⊗ Z) s)
    tV = showTy (TTy (Y ⊗ Z) s)
    tI = showTy (TTy Y t)
    addOp = if isFloat s then "arith.addf" else "arith.addi"
    indent : List String → List String
    indent = List.map ("  " <>_)

    inner : String → String → List String → List String
    inner outName acc ivs =
      (r <> "_ix = tensor.extract " <> i <> "[" <> intersperse ", " yIvs <> "] : " <> tI)
      ∷ (r <> "_u = arith.index_castui " <> r <> "_ix : " <> tc <> " to index")
      ∷ (r <> "_n = arith.constant " <> showℕ n <> " : index")
      ∷ (r <> "_j = arith.minui " <> r <> "_u, " <> r <> "_n : index")
      ∷ (r <> "_v = tensor.extract " <> v <> "[" <> intersperse ", " ivs <> "] : " <> tV)
      ∷ (r <> "_c = tensor.extract " <> acc <> "[" <> intersperse ", " ((r <> "_j") ∷ zIvs) <> "] : " <> tO)
      ∷ (r <> "_s = " <> addOp <> " " <> r <> "_c, " <> r <> "_v : " <> sc)
      ∷ (outName <> " = tensor.insert " <> r <> "_s into " <> acc <> "[" <> intersperse ", " ((r <> "_j") ∷ zIvs) <> "] : " <> tO)
      ∷ []
      where
        yIvs = List.take (rank Y) ivs
        zIvs = List.drop (rank Y) ivs

    foldLoops : List ℕ → ℕ → String → String → List String → List String
    foldLoops []       _ outName acc ivs = inner outName acc (List.reverse ivs)
    foldLoops (d ∷ ds) k outName acc ivs =
      (r <> "_lb" <> sk <> " = arith.constant 0 : index")
      ∷ (r <> "_ub" <> sk <> " = arith.constant " <> showℕ d <> " : index")
      ∷ (r <> "_st" <> sk <> " = arith.constant 1 : index")
      ∷ (outName <> " = scf.for " <> iv <> " = " <> r <> "_lb" <> sk <> " to " <> r <> "_ub" <> sk
         <> " step " <> r <> "_st" <> sk <> " iter_args(" <> a <> " = " <> acc <> ") -> (" <> tO <> ") {")
      ∷ indent (foldLoops ds (suc k) nextRes a (iv ∷ ivs) List.++ ("scf.yield " <> nextRes <> " : " <> tO) ∷ [])
      List.++ ("}" ∷ [])
      where
        sk = showℕ k
        iv = r <> "_i" <> sk
        a  = r <> "_a" <> sk
        nextRes = r <> "_w" <> sk
printIota (slice s lo m hi Z) (‵ x) (‵ r) =
  (r <> " = tensor.extract_slice " <> x <> "[" <> intersperse ", " (showℕ lo ∷ zeros) <> "] ["
     <> intersperse ", " (showℕ m ∷ List.map showℕ dz) <> "] ["
     <> intersperse ", " ("1" ∷ ones) <> "] : "
     <> showTy (TTy (ι (lo + (m + hi)) ⊗ Z) s) <> " to " <> showTy (TTy (ι m ⊗ Z) s)) ∷ []
  where
    import Data.List.Base as List
    open import Data.String.Base using (intersperse)
    dz    = dimsᴾ Z
    zeros = List.map (λ _ → "0") dz
    ones  = List.map (λ _ → "1") dz
printIota (pad s lo m hi Z) (‵ x) (‵ r) =
  (r <> "_z = arith.constant " <> literal s 0 <> " : " <> sc)
  ∷ (r <> " = tensor.pad " <> x <> " low[" <> intersperse ", " (showℕ lo ∷ zeros) <> "] high["
       <> intersperse ", " (showℕ hi ∷ zeros) <> "] {")
  ∷ ("^bb0(" <> intersperse ", " (List.map (λ k → r <> "_i" <> showℕ k <> ": index") (List.upTo (suc (List.length dz)))) <> "):")
  ∷ ("  tensor.yield " <> r <> "_z : " <> sc)
  ∷ ("} : " <> showTy (TTy (ι m ⊗ Z) s) <> " to " <> showTy (TTy (ι (lo + (m + hi)) ⊗ Z) s)) ∷ []
  where
    import Data.List.Base as List
    open import Data.String.Base using (intersperse)
    sc    = showScalar s
    dz    = dimsᴾ Z
    zeros = List.map (λ _ → "0") dz
printIota (concat s m n Z) (‵ x , ‵ y) (‵ r) =
  (r <> " = tensor.concat dim(0) " <> x <> ", " <> y <> " : ("
     <> showTy (TTy (ι m ⊗ Z) s) <> ", " <> showTy (TTy (ι n ⊗ Z) s) <> ") -> "
     <> showTy (TTy (ι (m + n) ⊗ Z) s)) ∷ []
printIota (reshape s S T) (‵ x) (‵ r) =
  (r <> "_sh = arith.constant dense<[" <> intersperse ", " (List.map showℕ dt) <> "]> : tensor<"
     <> showℕ (List.length dt) <> "xindex>")
  ∷ (r <> " = tensor.reshape " <> x <> "(" <> r <> "_sh) : ("
       <> showTy (TTy S s) <> ", tensor<" <> showℕ (List.length dt) <> "xindex>) -> "
       <> showTy (TTy T s)) ∷ []
  where
    import Data.List.Base as List
    open import Data.String.Base using (intersperse)
    dt = dimsᴾ T
