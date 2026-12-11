{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- linalg.generic, in three well-behaved forms.  For inputs on shapes
-- Ss, index maps fs : Z → Ss (one per input) and a scalar body
-- b : Args Ss s ⇒ S s over Arith:
--
--   map s fs b         : Ins Ss s → tensor Z      z ↦ b (x₁ (f₁ z), …)
--   reduce s g         : tensor Z → tensor T      g_!  (sum over fibres)
--   mapReduce s fs g b : Ins Ss s → tensor T      g_! ∘ map s fs b
--
-- A tensor on S is a function out of P S; MLIR sees dimsᴾ S.  `map`
-- prints with an identity output map and only parallel iterators;
-- the other two print a zero-filled output, body acc + b(…), and the
-- axes of Z that g drops as reductions.  `mapReduce` is the fused
-- form: ⟦ reduce g ∘ map fs b ⟧ = ⟦ mapReduce fs g b ⟧ holds by refl
-- (fusion), see Linalg.Laws for this and the other laws.
--
-- Side conditions linalg needs (decidable, discharged by tt on closed
-- programs): every axis of Z occurs in some indexing map (loop bounds
-- are inferable), and g uses each axis at most once (the output map is
-- a projected permutation).
------------------------------------------------------------------------

module Signature.Linalg where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_; not) renaming (T to True)
open import Data.List.Base as List using (List; []; _∷_; _++_; upTo)
open import Data.Bool.ListAction using (all; any)
open import Data.Nat.Base using (ℕ; suc; _≡ᵇ_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String; intersperse) renaming (_++_ to _<>_)
open import Data.Unit.Base using (tt)
open import Level using (lift)
open import Function.Base using (_∘_; case_of_)

open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Linear.Index
open import Signature.Arith as Arith using (Arith; S)
import Syntax.Free Arith as A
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

-- One index map out of Z per input.
infixr 5 _∷_
data Maps (Z : Prod) : List Prod → Set where
  []  : Maps Z []
  _∷_ : ∀ {S Ss} → Z ⇒ⁱ S → Maps Z Ss → Maps Z (S ∷ Ss)

------------------------------------------------------------------------
-- Side conditions

private
  _∈ᵇ_ : ℕ → List ℕ → Bool
  i ∈ᵇ xs = any (i ≡ᵇ_) xs

  distinct : List ℕ → Bool
  distinct []       = true
  distinct (x ∷ xs) = not (x ∈ᵇ xs) ∧ distinct xs

resultsAll : ∀ {Z Ss} → Maps Z Ss → List ℕ
resultsAll []       = []
resultsAll (f ∷ fs) = results f ++ resultsAll fs

covers : ∀ {Z} → List ℕ → Bool
covers {Z} used = all (_∈ᵇ used) (upTo (rank Z))

validReduce : ∀ {Z T} → Z ⇒ⁱ T → Bool
validReduce g = distinct (results g)

validMapReduce : ∀ {Z Ss T} → Maps Z Ss → Z ⇒ⁱ T → Bool
validMapReduce {Z} fs g = covers {Z} (resultsAll fs ++ results g) ∧ distinct (results g)

------------------------------------------------------------------------
-- Generators

data Linalg : Sig where
  map       : ∀ s {Z Ss} (fs : Maps Z Ss) (b : Args Ss s A.⇒ Arith.S s) →
              Linalg (Ins Ss s) (Tsr Z s)
  reduce    : ∀ s {Z T} (g : Z ⇒ⁱ T) → .{True (validReduce g)} →
              Linalg (Tsr Z s) (Tsr T s)
  mapReduce : ∀ s {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ⁱ T) (b : Args Ss s A.⇒ Arith.S s) →
              .{True (validMapReduce fs g)} → Linalg (Ins Ss s) (Tsr T s)

-- The product body, and binary contraction as a special case.
mulBody : ∀ s → Args (𝟏 ∷ 𝟏 ∷ []) s A.⇒ Arith.S s
mulBody s = A.gen (Arith.mul s) A.∘ A.⟨ A.π₁ , A.π₁ A.∘ A.π₂ ⟩

------------------------------------------------------------------------
-- Reference semantics

module Reference {c ℓ} (R : Scalar → RawSemiring c ℓ) where
  open import Semantics.Reference R using (RefCC; ⟦_⟧ᵀ; Car)
  open import Syntax.Free.Universal Linalg RefCC ⟦_⟧ᵀ public
    using (Gens; ⟦_⟧ₒ; module Interpret)
  module Ar = Arith.Reference R

  -- Gather every input at the iteration point z.
  gatherAll : ∀ {s Z Ss} → Maps Z Ss → ⟦ Ins Ss s ⟧ₒ → P Z → ⟦ Args Ss s ⟧ₒ
  gatherAll []       _        z = lift tt
  gatherAll (f ∷ fs) (x , xs) z = x (⟦ f ⟧ z) , gatherAll fs xs z

  ⟦_⟧ᴳ : Gens
  ⟦ map s fs b           ⟧ᴳ xs z = Ar.⟦ b ⟧ (gatherAll fs xs z)
  ⟦ reduce s g           ⟧ᴳ v    = Linear.Einsum.Base.scatter (R s) g v
  ⟦ mapReduce s fs g b   ⟧ᴳ xs   =
    Linear.Einsum.Base.scatter (R s) g (λ z → Ar.⟦ b ⟧ (gatherAll fs xs z))

  open Interpret ⟦_⟧ᴳ public

------------------------------------------------------------------------
-- MLIR printing

open import Codegen.Emit using (PrintGen; Names; names; showScalar; showTy; module Emit)
open import Codegen.Block Arith using (ext; ε)
open import Codegen.Functor Arith using (emit)
open import Syntax.Ty using (All; ⟨⟩; ‵_; _,_)

private
  module AE = Emit Arith.printArith

  iterators : ∀ {Z T} → Z ⇒ⁱ T → List String
  iterators {Z} g =
    List.map (λ i → if i ∈ᵇ results g then "\"parallel\"" else "\"reduction\"") (upTo (rank Z))

  parallel : ℕ → List String
  parallel n = List.map (λ _ → "\"parallel\"") (upTo n)

  mapsAll : ∀ {Z Ss} → Maps Z Ss → List String
  mapsAll []       = []
  mapsAll (f ∷ fs) = affineMap f ∷ mapsAll fs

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
       <> "], iterator_types = [" <> intersperse ", " iters <> "]} ins("
       <> intersperse ", " ins <> " : " <> intersperse ", " insTys
       <> ") outs(" <> out <> " : " <> tO <> ") {")
    ∷ region List.++ ("} -> " <> tO) ∷ []

  zeroFill : (r sc tO : String) → Scalar → List String
  zeroFill r sc tO s =
      (r <> "_init = tensor.empty() : " <> tO)
    ∷ (r <> "_zero = arith.constant " <> Arith.literal s 0 <> " : " <> sc)
    ∷ (r <> "_fill = linalg.fill ins(" <> r <> "_zero : " <> sc <> ") outs("
         <> r <> "_init : " <> tO <> ") -> " <> tO)
    ∷ []

  -- The body region: block arguments, the body, and the yield.  With
  -- accumulate, the yielded value is acc + body.
  region : ∀ (Ss : List Prod) s → (accumulate : Bool) → String → (b : Args Ss s A.⇒ Arith.S s) → List String
  region Ss s acc r b =
    case showScalar s of λ sc →
    case argNames Ss {s} (r <> "_a") 0 of λ as →
    case AE.printBlockWith (r <> "_t") (emit b) (ext ε as) 0 of λ (body , res) →
    case intersperse "" (names res) of λ y →
    ("^bb0(" <> intersperse ", " (List.map (λ a → a <> ": " <> sc) (names as List.++ (r <> "_c") ∷ [])) <> "):")
    ∷ List.map ("  " <>_)
        (body List.++
         (if acc
          then (r <> "_q = arith.add" <> (if Arith.isFloat s then "f" else "i") <> " "
                  <> r <> "_c, " <> y <> " : " <> sc)
             ∷ ("linalg.yield " <> r <> "_q : " <> sc) ∷ []
          else ("linalg.yield " <> y <> " : " <> sc) ∷ []))

printLinalg : PrintGen Linalg
printLinalg (map s {Z} {Ss} fs b) xs (‵ r) =
  case showScalar s of λ sc →
  case showTy (TTy Z s) of λ tO →
  (r <> "_init = tensor.empty() : " <> tO)
  ∷ generic r (r <> "_init") sc tO (mapsAll fs List.++ affineMap (idⁱ Z) ∷ [])
            (parallel (rank Z)) (names xs) (tys Ss s) (region Ss s false r b)
printLinalg (reduce s {Z} {T} g) (‵ x) (‵ r) =
  case showScalar s of λ sc →
  case showTy (TTy T s) of λ tO →
  zeroFill r sc tO s
  List.++ generic r (r <> "_fill") sc tO (affineMap (idⁱ Z) ∷ affineMap g ∷ [])
            (iterators g) (x ∷ []) (showTy (TTy Z s) ∷ [])
            (region (Z ∷ []) s true r (A.π₁))
printLinalg (mapReduce s {Z} {Ss} {T} fs g b) xs (‵ r) =
  case showScalar s of λ sc →
  case showTy (TTy T s) of λ tO →
  zeroFill r sc tO s
  List.++ generic r (r <> "_fill") sc tO (mapsAll fs List.++ affineMap g ∷ [])
            (iterators g) (names xs) (tys Ss s) (region Ss s true r b)
