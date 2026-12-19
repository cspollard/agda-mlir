{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- linalg.generic, in three well-behaved forms (and a fourth, the window
-- scatter, below).  For inputs on shapes
-- Ss, index maps fs : Z → Ss (one per input) and a scalar body
-- b : Args Ss s ⇒ S s over Body = Arith ⊕ Real:
--
--   map s fs b           : Ins Ss s → tensor Z    z ↦ b (x₁ (f₁ z), …)
--   reduce s c g         : tensor Z → tensor T    combine over fibres of g
--   mapReduce s c fs g b : Ins Ss s → tensor T    reduce s c g ∘ map s fs b
--
-- The combiner c is sumᶜ (g_!, in any semiring) or maxᶜ (floats only,
-- unit -∞).
--
-- A tensor on S is a function out of P S; MLIR sees dimsᴾ S.  `map`
-- prints with an identity output map and only parallel iterators;
-- the other two print an output filled with the combiner's unit, body
-- acc ⊙ b(…), and the
-- axes of Z that g drops as reductions.  `mapReduce` is the fused
-- form: ⟦ reduce g ∘ map fs b ⟧ = ⟦ mapReduce fs g b ⟧ holds by refl
-- (fusion), see Linalg.Theory for this and the other laws.
--
-- Window scatter.  A window read (convolution, pooling) has no
-- projection as index map, so its adjoint, needed by reverse-mode AD
-- (AD.Full.Lin), is not a mapReduce (output maps are projections).
--
--   scatterᵃ s g : tensor Z → tensor T     t ↦ Σ_{z : g z = t} v z
--
-- (sum, over any semiring) for an affine map g, windows included.  It
-- prints as a linalg.generic whose output map is g itself, an affine
-- map such as (d0, d1, d2) -> (d0 * 2 + d1): iterators are parallel for
-- the axes g reads plainly and reduction for all others (window
-- axes, axes g drops), so MLIR accumulates in order.  The output is
-- always filled with zero first (cells that no z reaches stay 0).
-- Its gather is `map` with the same g among its index maps.  If g reads
-- every axis plainly the op has no reduction axis and g is injective:
-- the body then yields the value without reading the filled output (a
-- parallel-only generic that reads its output is miscompiled by
-- --linalg-fuse-elementwise-ops, see `accumulate`); unreached cells
-- keep their 0.
--
-- Side conditions linalg needs (decidable, discharged by tt on closed
-- programs): every axis of Z occurs as a plain result of some indexing
-- map (loop bounds are inferable; windows do not count), and g uses
-- each axis at most once (the output map is a projected permutation).
------------------------------------------------------------------------

module Signature.Linalg where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; if_then_else_; not) renaming (T to True)
open import Data.List.Base as List using (List; []; _∷_; _++_; upTo)
open import Data.Bool.ListAction using (all; any)
open import Data.Nat.Base using (ℕ; suc; _≡ᵇ_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.String.Base using (String; intersperse) renaming (_++_ to _<>_)
open import Data.Unit.Base using (tt)
open import Level using (lift)
open import Function.Base using (_∘_; case_of_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Linear.Index
open import Linear.Index.Affine using (_⇒ᵃ_; ⟦_⟧ᵃ; dimsᵃ; affineMapᵃ; idᵃ)
open import Signature.Arith as Arith using (Arith; S; isFloat)
open import Signature.Real using (Body; RealOps; printBody; negInf)
import Syntax.Free Body as A
import Linear.Einsum.Base

------------------------------------------------------------------------
-- Objects

-- The tensor object on a product shape.
Tsr : Prod → Scalar → Obj
Tsr S s = ‵ tensor S s

TTy : Prod → Scalar → Ty
TTy S s = tensor S s

-- Several input tensors, and one scalar per input.
Ins : List Prod → Scalar → Obj
Ins []       s = 𝟙
Ins (S ∷ Ss) s = Tsr S s × Ins Ss s

Args : List Prod → Scalar → Obj
Args []       s = 𝟙
Args (_ ∷ Ss) s = Arith.S s × Args Ss s

-- One affine index map out of Z per input (Linear.Index.Affine:
-- projections, and windows for convolution and pooling).
infixr 5 _∷_
data Maps (Z : Prod) : List Prod → Set where
  []  : Maps Z []
  _∷_ : ∀ {S Ss} → Z ⇒ᵃ S → Maps Z Ss → Maps Z (S ∷ Ss)

------------------------------------------------------------------------
-- Side conditions

private
  _∈ᵇ_ : ℕ → List ℕ → Bool
  i ∈ᵇ xs = any (i ≡ᵇ_) xs

distinct : List ℕ → Bool
distinct []       = true
distinct (x ∷ xs) = not (x ∈ᵇ xs) ∧ distinct xs

-- Conjunction of side conditions.
both : ∀ {a b} → True a → True b → True (a ∧ b)
both {true} {true} _ _ = tt

resultsAll : ∀ {Z Ss} → Maps Z Ss → List ℕ
resultsAll []       = []
resultsAll (f ∷ fs) = dimsᵃ f ++ resultsAll fs

covers : ∀ {Z} → List ℕ → Bool
covers {Z} used = all (_∈ᵇ used) (upTo (rank Z))

-- Doubling a list of read axes keeps the iteration space covered (a
-- tangent map reads each input and its tangent through the same maps).
private
  orˡ : ∀ {a b} → True a → True (a ∨ b)
  orˡ {true} _ = tt

  orʳ : ∀ a {b} → True b → True (a ∨ b)
  orʳ true  _ = tt
  orʳ false t = t

  ∨-mono : ∀ a {b b′} → (True b → True b′) → True (a ∨ b) → True (a ∨ b′)
  ∨-mono true  f t = tt
  ∨-mono false f t = f t

  ∧-mono : ∀ {a a′ b b′} → (True a → True a′) → (True b → True b′) → True (a ∧ b) → True (a′ ∧ b′)
  ∧-mono {true}  f g t = both (f tt) (g t)
  ∧-mono {false} f g ()

  mem-++ˡ : ∀ x u v → True (x ∈ᵇ u) → True (x ∈ᵇ (u ++ v))
  mem-++ˡ x []       v ()
  mem-++ˡ x (y ∷ u)  v t = ∨-mono (x ≡ᵇ y) (mem-++ˡ x u v) t

  mem-++ʳ : ∀ x v u → True (x ∈ᵇ u) → True (x ∈ᵇ (v ++ u))
  mem-++ʳ x []      u t = t
  mem-++ʳ x (y ∷ v) u t = orʳ (x ≡ᵇ y) (mem-++ʳ x v u t)

  mem-split : ∀ x u v → True (x ∈ᵇ (u ++ v)) → True ((x ∈ᵇ u) ∨ (x ∈ᵇ v))
  mem-split x []      v t = t
  mem-split x (y ∷ u) v t = split (x ≡ᵇ y) t
    where
    split : ∀ a → True (a ∨ (x ∈ᵇ (u ++ v))) → True ((a ∨ (x ∈ᵇ u)) ∨ (x ∈ᵇ v))
    split true  _ = tt
    split false r = mem-split x u v r

  orElim : ∀ m n {C : Set} → (True m → C) → (True n → C) → True (m ∨ n) → C
  orElim true  n f g t = f tt
  orElim false n f g t = g t

  all-mono : ∀ {u u′} (xs : List ℕ) → (∀ x → True (x ∈ᵇ u) → True (x ∈ᵇ u′)) →
             True (all (_∈ᵇ u) xs) → True (all (_∈ᵇ u′) xs)
  all-mono []       h t = tt
  all-mono {u} {u′} (x ∷ xs) h t =
    ∧-mono {x ∈ᵇ u} {x ∈ᵇ u′} {all (_∈ᵇ u) xs} {all (_∈ᵇ u′) xs} (h x) (all-mono {u} {u′} xs h) t

covers-dup : ∀ {Z} (a g : List ℕ) → True (covers {Z} (a ++ g)) → True (covers {Z} ((a ++ a) ++ g))
covers-dup {Z} a g = all-mono {a ++ g} {(a ++ a) ++ g} (upTo (rank Z)) h
  where
  h : ∀ x → True (x ∈ᵇ (a ++ g)) → True (x ∈ᵇ ((a ++ a) ++ g))
  h x t = orElim (x ∈ᵇ a) (x ∈ᵇ g)
            (λ ta → mem-++ˡ x (a ++ a) g (mem-++ˡ x a a ta))
            (λ tg → mem-++ʳ x (a ++ a) g tg)
            (mem-split x a g t)

-- How a reduction combines values.
data Comb : Set where
  sumᶜ maxᶜ : Comb

combOk : Scalar → Comb → Bool
combOk s sumᶜ = true
combOk s maxᶜ = isFloat s

validReduce : ∀ {Z T} → Scalar → Comb → Z ⇒ⁱ T → Bool
validReduce s c g = combOk s c ∧ distinct (results g)

validMapReduce : ∀ {Z Ss T} → Scalar → Comb → Maps Z Ss → Z ⇒ⁱ T → Bool
validMapReduce {Z} s c fs g =
  combOk s c ∧ covers {Z} (resultsAll fs ++ results g) ∧ distinct (results g)

------------------------------------------------------------------------
-- Generators

data Linalg : Sig where
  map       : ∀ s {Z Ss} (fs : Maps Z Ss) (b : Args Ss s A.⇒ Arith.S s) →
              Linalg (Ins Ss s) (Tsr Z s)
  reduce    : ∀ s (c : Comb) {Z T} (g : Z ⇒ⁱ T) → .{True (validReduce s c g)} →
              Linalg (Tsr Z s) (Tsr T s)
  mapReduce : ∀ s (c : Comb) {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ⁱ T)
              (b : Args Ss s A.⇒ Arith.S s) →
              .{True (validMapReduce s c fs g)} → Linalg (Ins Ss s) (Tsr T s)
  -- Sum over the fibres of an affine map (windows allowed): the adjoint
  -- of reading through it.  See "Window scatter" above.
  scatterᵃ  : ∀ s {Z T} (g : Z ⇒ᵃ T) → Linalg (Tsr Z s) (Tsr T s)

-- A map with two results: one pass over the iteration space computing a
-- pair of values from the same arguments, so that the two output tensors
-- share the body's work (used for forward-mode AD, whose primal and
-- tangent come from one evaluation of the body; AD.Forward.Linalg).  A
-- separate signature, so the dialect's other passes need not know it.
data MapPair : Sig where
  mapPair : ∀ s {Z Ss} (fs : Maps Z Ss) (b : Args Ss s A.⇒ (Arith.S s × Arith.S s)) →
            MapPair (Ins Ss s) (Tsr Z s × Tsr Z s)
  -- The same with each result summed over the fibres of g: a mapReduce
  -- sum with two accumulators, one pass and no intermediate tensors.
  mapReducePair : ∀ s {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ⁱ T) (b : Args Ss s A.⇒ (Arith.S s × Arith.S s)) →
                  .{True (validMapReduce s sumᶜ fs g)} → MapPair (Ins Ss s) (Tsr T s × Tsr T s)

-- The product body, and binary contraction as a special case.
mulBody : ∀ s → Args (𝟏 ∷ 𝟏 ∷ []) s A.⇒ Arith.S s
mulBody s = A.gen (inj₁ (Arith.mul s)) A.∘ A.⟨ A.π₁ , A.π₁ A.∘ A.π₂ ⟩

------------------------------------------------------------------------
-- Reference semantics

module Reference {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R) where
  open import Semantics.Reference R using (RefCC; ⟦_⟧ᵀ; Car)
  open import Syntax.Free.Universal Linalg RefCC ⟦_⟧ᵀ public
    using (Gens; ⟦_⟧ₒ; module Interpret)
  module Ar = Signature.Real.Reference R ops

  -- Combine v over the fibres of g.
  combine : ∀ s → Comb → ∀ {Z T} → Z ⇒ⁱ T → (P Z → Car s) → P T → Car s
  combine s sumᶜ g v = Linear.Einsum.Base.scatter (R s) g v
  combine s maxᶜ {Z} {T} g v t =
    foldᴾ (RealOps.-∞ ops s) (RealOps._⊔_ ops s) Z
          (λ z → if eqᴾ T t (⟦ g ⟧ z) then v z else RealOps.-∞ ops s)

  -- Gather every input at the iteration point z.
  gatherAll : ∀ {s Z Ss} → Maps Z Ss → ⟦ Ins Ss s ⟧ₒ → P Z → ⟦ Args Ss s ⟧ₒ
  gatherAll []       _        z = lift tt
  gatherAll (f ∷ fs) (x , xs) z = x (⟦ f ⟧ᵃ z) , gatherAll fs xs z

  ⟦_⟧ᴳ : Gens
  ⟦ map s fs b           ⟧ᴳ xs z = Ar.⟦ b ⟧ (gatherAll fs xs z)
  ⟦ reduce s c g         ⟧ᴳ v    = combine s c g v
  ⟦ mapReduce s c fs g b ⟧ᴳ xs   = combine s c g (λ z → Ar.⟦ b ⟧ (gatherAll fs xs z))
  ⟦ scatterᵃ s g         ⟧ᴳ v    = Linear.Einsum.Base.scatterᶠ (R s) ⟦ g ⟧ᵃ v

  open Interpret ⟦_⟧ᴳ public

  -- The two-result map: its two components are the maps of the two
  -- components of the body.
  ⟦_⟧ᴾ : ∀ {A B} → MapPair A B → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
  ⟦ mapPair s fs b ⟧ᴾ xs = (λ z → proj₁ (Ar.⟦ b ⟧ (gatherAll fs xs z))) , (λ z → proj₂ (Ar.⟦ b ⟧ (gatherAll fs xs z)))
  ⟦ mapReducePair s fs g b ⟧ᴾ xs =
    combine s sumᶜ g (λ z → proj₁ (Ar.⟦ b ⟧ (gatherAll fs xs z)))
    , combine s sumᶜ g (λ z → proj₂ (Ar.⟦ b ⟧ (gatherAll fs xs z)))

------------------------------------------------------------------------
-- MLIR printing

open import Codegen.Emit using (PrintGen; Names; names; showScalar; showTy; module Emit)
open import Codegen.Block Body using (ext; ε)
open import Codegen.Functor Body using (emit)
import Signature.Real
open import Syntax.Ty using (All; ⟨⟩; ‵_; _,_)

private
  module AE = Emit printBody

  iterators : ∀ {Z T} → Z ⇒ⁱ T → List String
  iterators {Z} g =
    List.map (λ i → if i ∈ᵇ results g then "\"parallel\"" else "\"reduction\"") (upTo (rank Z))

  -- Parallel exactly for the axes that g reads plainly.
  iteratorsᵃ : ∀ {Z T} → Z ⇒ᵃ T → List String
  iteratorsᵃ {Z} g =
    List.map (λ i → if i ∈ᵇ dimsᵃ g then "\"parallel\"" else "\"reduction\"") (upTo (rank Z))

  parallel : ℕ → List String
  parallel n = List.map (λ _ → "\"parallel\"") (upTo n)

  mapsAll : ∀ {Z Ss} → Maps Z Ss → List String
  mapsAll []       = []
  mapsAll (f ∷ fs) = affineMapᵃ f ∷ mapsAll fs

  tys : List Prod → Scalar → List String
  tys []       s = []
  tys (S ∷ Ss) s = showTy (TTy S s) ∷ tys Ss s

  -- Names of the region's block arguments for the inputs.
  argNames : ∀ (Ss : List Prod) {s} → String → ℕ → Names (Args Ss s)
  argNames []       p i = ⟨⟩
  argNames (_ ∷ Ss) p i = ‵ (p <> show i) , argNames Ss p (suc i)

  -- The generic op: outs is r_out (r_init for maps, r_fill otherwise).
  generic : (r out sc tO : String) (maps iters ins insTys : List String) →
            (region : List String) → List String
  generic r out sc tO maps iters ins insTys region =
    (r <> " = linalg.generic {indexing_maps = [" <> intersperse ", " maps
       <> "], iterator_types = [" <> intersperse ", " iters <> "]}" <> insClause ins insTys
       <> " outs(" <> out <> " : " <> tO <> ") {")
    ∷ region List.++ ("} -> " <> tO) ∷ []
    where
    -- (no clause for no inputs)
    insClause : List String → List String → String
    insClause [] _      = ""
    insClause ins insTys = " ins(" <> intersperse ", " ins <> " : " <> intersperse ", " insTys <> ")"

  unitLit : Comb → Scalar → String
  unitLit sumᶜ s = Arith.literal s 0
  unitLit maxᶜ s = negInf s

  combOp : Comb → Scalar → String
  combOp sumᶜ s = if Arith.isFloat s then "addf" else "addi"
  combOp maxᶜ s = "maximumf"

  zeroFill : (r sc tO : String) → Scalar → Comb → List String
  zeroFill r sc tO s c =
      (r <> "_init = tensor.empty() : " <> tO)
    ∷ (r <> "_zero = arith.constant " <> unitLit c s <> " : " <> sc)
    ∷ (r <> "_fill = linalg.fill ins(" <> r <> "_zero : " <> sc <> ") outs("
         <> r <> "_init : " <> tO <> ") -> " <> tO)
    ∷ []

  -- The output of a combining op, and its combiner.  With no reduction
  -- axis (g's results cover the iteration space; they are distinct, so
  -- every output entry has exactly one preimage) the op is pointwise:
  -- unit ⊙ b = b, so it is emitted as a map, writing an empty tensor
  -- without reading it.  (A parallel-only generic that reads its
  -- filled output is miscompiled by --linalg-fuse-elementwise-ops: the
  -- fused op accumulates into that output once per fused iteration.)
  accumulate : ∀ {Z T} → Z ⇒ⁱ T → (r sc tO : String) → Scalar → Comb →
               (String → Maybe Comb → List String) → List String
  accumulate {Z} g r sc tO s c k =
    if covers {Z} (results g)
    then (r <> "_init = tensor.empty() : " <> tO) ∷ k (r <> "_init") nothing
    else zeroFill r sc tO s c List.++ k (r <> "_fill") (just c)

  -- The body region: block arguments, the body, and the yield.  With
  -- a combiner, the yielded value is acc ⊙ body.
  region : ∀ (Ss : List Prod) s → Maybe Comb → String → (b : Args Ss s A.⇒ Arith.S s) → List String
  region Ss s acc r b =
    case showScalar s of λ sc →
    case argNames Ss {s} (r <> "_a") 0 of λ as →
    case AE.printBlockWith (r <> "_t") (emit b) (ext ε as) 0 of λ (body , res) →
    case intersperse "" (names res) of λ y →
    ("^bb0(" <> intersperse ", " (List.map (λ a → a <> ": " <> sc) (names as List.++ (r <> "_c") ∷ [])) <> "):")
    ∷ List.map ("  " <>_)
        (body List.++ yield acc sc y)
    where
      yield : Maybe Comb → String → String → List String
      yield nothing  sc y = ("linalg.yield " <> y <> " : " <> sc) ∷ []
      yield (just c) sc y =
          (r <> "_q = arith." <> combOp c s <> " " <> r <> "_c, " <> y <> " : " <> sc)
        ∷ ("linalg.yield " <> r <> "_q : " <> sc) ∷ []

printLinalg : PrintGen Linalg
printLinalg (map s {Z} {Ss} fs b) xs (‵ r) =
  case showScalar s of λ sc →
  case showTy (TTy Z s) of λ tO →
  (r <> "_init = tensor.empty() : " <> tO)
  ∷ generic r (r <> "_init") sc tO (mapsAll fs List.++ affineMap (idⁱ Z) ∷ [])
            (parallel (rank Z)) (names xs) (tys Ss s) (region Ss s nothing r b)
printLinalg (reduce s c {Z} {T} g) (‵ x) (‵ r) =
  case showScalar s of λ sc →
  case showTy (TTy T s) of λ tO →
  accumulate {Z} g r sc tO s c λ out acc →
  generic r out sc tO (affineMap (idⁱ Z) ∷ affineMap g ∷ [])
          (iterators g) (x ∷ []) (showTy (TTy Z s) ∷ [])
          (region (Z ∷ []) s acc r (A.π₁))
printLinalg (scatterᵃ s {Z} {T} g) (‵ x) (‵ r) =
  case showScalar s of λ sc →
  case showTy (TTy T s) of λ tO →
  zeroFill r sc tO s sumᶜ List.++
  generic r (r <> "_fill") sc tO (affineMap (idⁱ Z) ∷ affineMapᵃ g ∷ [])
          (iteratorsᵃ g) (x ∷ []) (showTy (TTy Z s) ∷ [])
          (region (Z ∷ []) s acc r (A.π₁))
  where
    -- With no reduction axis (g reads every axis plainly, so it is
    -- injective) each cell is written at most once: yield the value
    -- without reading the filled output (see accumulate).
    acc : Maybe Comb
    acc = if covers {Z} (dimsᵃ g) then nothing else just sumᶜ
printLinalg (mapReduce s c {Z} {Ss} {T} fs g b) xs (‵ r) =
  case showScalar s of λ sc →
  case showTy (TTy T s) of λ tO →
  accumulate {Z} g r sc tO s c λ out acc →
  generic r out sc tO (mapsAll fs List.++ affineMap g ∷ [])
          (iterators g) (names xs) (tys Ss s) (region Ss s acc r b)

-- The two-result map as one generic op with two outputs and a region
-- yielding both values (the body's two results share its operations).
printMapPair : PrintGen MapPair
printMapPair (mapPair s {Z} {Ss} fs b) xs (‵ r₁ , ‵ r₂) =
  case showScalar s of λ sc →
  case showTy (TTy Z s) of λ tO →
  case argNames Ss {s} (r₁ <> "_a") 0 of λ as →
  case AE.printBlockWith (r₁ <> "_t") (emit b) (ext ε as) 0 of λ (body , res) →
  (r₁ <> "_init = tensor.empty() : " <> tO)
  ∷ (r₂ <> "_init = tensor.empty() : " <> tO)
  ∷ (r₁ <> ", " <> r₂ <> " = linalg.generic {indexing_maps = ["
       <> intersperse ", " (mapsAll fs List.++ affineMap (idⁱ Z) ∷ affineMap (idⁱ Z) ∷ [])
       <> "], iterator_types = [" <> intersperse ", " (parallel (rank Z)) <> "]}"
       <> insClause (names xs) (tys Ss s)
       <> " outs(" <> r₁ <> "_init, " <> r₂ <> "_init : " <> tO <> ", " <> tO <> ") {")
  ∷ ("^bb0(" <> intersperse ", " (List.map (λ a → a <> ": " <> sc)
                                  (names as List.++ (r₁ <> "_c") ∷ (r₂ <> "_c") ∷ [])) <> "):")
  ∷ List.map ("  " <>_) (body List.++ ("linalg.yield " <> intersperse ", " (names res) <> " : " <> sc <> ", " <> sc) ∷ [])
  List.++ ("} -> (" <> tO <> ", " <> tO <> ")") ∷ []
  where
    insClause : List String → List String → String
    insClause [] _        = ""
    insClause ins insTys = " ins(" <> intersperse ", " ins <> " : " <> intersperse ", " insTys <> ")"
printMapPair (mapReducePair s {Z} {Ss} {T} fs g b) xs (‵ r₁ , ‵ r₂) =
  case showScalar s of λ sc →
  case showTy (TTy T s) of λ tO →
  case argNames Ss {s} (r₁ <> "_a") 0 of λ as →
  case AE.printBlockWith (r₁ <> "_t") (emit b) (ext ε as) 0 of λ (body , res) →
  -- With no reduction axis the op is pointwise (see accumulate): write
  -- empty tensors without reading them.  Otherwise fill with zero and
  -- accumulate.
  case covers {Z} (results g) of λ pointwise →
  outputs pointwise sc tO
  List.++ ((r₁ <> ", " <> r₂ <> " = linalg.generic {indexing_maps = ["
       <> intersperse ", " (mapsAll fs List.++ affineMap g ∷ affineMap g ∷ [])
       <> "], iterator_types = [" <> intersperse ", " (iterators g) <> "]}"
       <> insClause (names xs) (tys Ss s)
       <> " outs(" <> out r₁ pointwise <> ", " <> out r₂ pointwise <> " : " <> tO <> ", " <> tO <> ") {")
  ∷ ("^bb0(" <> intersperse ", " (List.map (λ a → a <> ": " <> sc)
                                  (names as List.++ (r₁ <> "_c") ∷ (r₂ <> "_c") ∷ [])) <> "):")
  ∷ List.map ("  " <>_) (body List.++ yield pointwise sc (names res))
  List.++ ("} -> (" <> tO <> ", " <> tO <> ")") ∷ [])
  where
    insClause : List String → List String → String
    insClause [] _        = ""
    insClause ins insTys = " ins(" <> intersperse ", " ins <> " : " <> intersperse ", " insTys <> ")"

    out : String → Bool → String
    out r pointwise = if pointwise then r <> "_init" else r <> "_fill"

    outputs : Bool → String → String → List String
    outputs true  sc tO = (r₁ <> "_init = tensor.empty() : " <> tO) ∷ (r₂ <> "_init = tensor.empty() : " <> tO) ∷ []
    outputs false sc tO = zeroFill r₁ sc tO s sumᶜ List.++ zeroFill r₂ sc tO s sumᶜ

    add : String
    add = if isFloat s then "addf" else "addi"

    yield : Bool → String → List String → List String
    yield true  sc ys = ("linalg.yield " <> intersperse ", " ys <> " : " <> sc <> ", " <> sc) ∷ []
    yield false sc ys =
        (r₁ <> "_q = arith." <> add <> " " <> r₁ <> "_c, " <> intersperse "" (List.take 1 ys) <> " : " <> sc)
      ∷ (r₂ <> "_q = arith." <> add <> " " <> r₂ <> "_c, " <> intersperse "" (List.drop 1 ys) <> " : " <> sc)
      ∷ ("linalg.yield " <> r₁ <> "_q, " <> r₂ <> "_q : " <> sc <> ", " <> sc) ∷ []
