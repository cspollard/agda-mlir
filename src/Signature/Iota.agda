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
------------------------------------------------------------------------

module Signature.Iota where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Fin.Base using (toℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.String.Base using (String) renaming (_++_ to _<>_)
open import Data.Bool.Base using (_∧_) renaming (T to True)
open import Linear.Index using (Prod; rank; idⁱ; affineMap)
open import Signature.Arith using (isWord; isFloat)
open import Signature.Real using (BitOps)

open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Linear.Index using (ι)
open import Signature.Linalg using (Tsr; TTy)
open import Codegen.Emit using (PrintGen; showScalar; showTy)
open import Data.Maybe.Base using (just; nothing; _>>=_)
import Data.Nat.Properties as ℕ
open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Syntax.DecEq using (Dec₂; ⌊_⌋; _≟ˢ_; _≟ᴾ_)

data Iota : Sig where
  iota    : (s : Scalar) (n : ℕ) → Iota 𝟙 (Tsr (ι n) s)
  uitofpᵀ : (s t : Scalar) (Z : Prod) → .{True (isWord s ∧ isFloat t)} → Iota (Tsr Z s) (Tsr Z t)

eqIota : Dec₂ Iota
eqIota (iota s m) (iota t n) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → ⌊ m ℕ.≟ n ⌋ >>= λ { refl → just refl } }
eqIota (uitofpᵀ s t Z) (uitofpᵀ s′ t′ Z′) =
  ⌊ s ≟ˢ s′ ⌋ >>= λ { refl → ⌊ t ≟ˢ t′ ⌋ >>= λ { refl → ⌊ Z ≟ᴾ Z′ ⌋ >>= λ { refl → just refl } } }
eqIota _ _ = nothing

module Reference {c ℓ} (R : Scalar → RawSemiring c ℓ) (bits : BitOps R) where
  open import Semantics.Reference R using (RefCC; ⟦_⟧ᵀ; fromℕ)
  open import Syntax.Free.Universal Iota RefCC ⟦_⟧ᵀ public
    using (Gens; ⟦_⟧ₒ; module Interpret)

  ⟦_⟧ᴳ : Gens
  ⟦ iota s n ⟧ᴳ _ k = fromℕ s (toℕ k)
  ⟦ uitofpᵀ s t Z ⟧ᴳ x p = BitOps.uitofpᵇ bits s t (x p)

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
