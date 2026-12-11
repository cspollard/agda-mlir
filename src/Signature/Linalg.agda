{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Tensor contractions along a span of index maps, as linalg.generic.
--
--   contract s f₁ f₂ g : tensor S₁ × tensor S₂ → tensor T
--
-- means  g_! (f₁* x · f₂* y)  (Linear.Einsum), with tensors read
-- through the MLIR boundary Pos ⌜S⌝ ≅ Tensor.Pos (dims ⌜S⌝).  It prints
-- as a zero-filled output and a linalg.generic whose body is
-- acc + a * b; the axes of Z that g drops are reductions.
--
-- `Valid` is the side condition linalg needs: every axis of Z occurs in
-- some indexing map (so loop bounds are inferable), and g uses each
-- axis at most once (so the output map is a projected permutation).
-- It is a decidable Bool, so closed instances discharge it with tt.
------------------------------------------------------------------------

module Signature.Linalg where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_; not) renaming (T to True)
open import Data.List.Base as List using (List; []; _∷_; _++_; upTo)
open import Data.Bool.ListAction using (all; any)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String; intersperse) renaming (_++_ to _<>_)
open import Function.Base using (_∘_)

open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Linear.Index
open import Linear.Shape.Flat using (dims; encode; decode)
import Linear.Einsum.Base

-- The tensor object on a product shape.
Tsr : Prod → Scalar → Obj
Tsr S s = ‵ tensor (dims ⌜ S ⌝) s

TTy : Prod → Scalar → Ty
TTy S s = tensor (dims ⌜ S ⌝) s

------------------------------------------------------------------------
-- Side condition

private
  _∈ᵇ_ : ℕ → List ℕ → Bool
  i ∈ᵇ xs = any (i ≡ᵇ_) xs

  distinct : List ℕ → Bool
  distinct []       = true
  distinct (x ∷ xs) = not (x ∈ᵇ xs) ∧ distinct xs

valid : ∀ {Z S₁ S₂ T} → Z ⇒ⁱ S₁ → Z ⇒ⁱ S₂ → Z ⇒ⁱ T → Bool
valid {Z} f₁ f₂ g =
  all (_∈ᵇ (results f₁ ++ results f₂ ++ results g)) (upTo (rank Z)) ∧ distinct (results g)

data Linalg : Sig where
  contract : ∀ (s : Scalar) {Z S₁ S₂ T} (f₁ : Z ⇒ⁱ S₁) (f₂ : Z ⇒ⁱ S₂) (g : Z ⇒ⁱ T) →
             .{True (valid f₁ f₂ g)} → Linalg (Tsr S₁ s × Tsr S₂ s) (Tsr T s)

------------------------------------------------------------------------
-- Reference semantics

module Reference {c ℓ} (R : Scalar → RawSemiring c ℓ) where
  open import Semantics.Reference R using (RefCC; ⟦_⟧ᵀ)
  open import Syntax.Free.Universal Linalg RefCC ⟦_⟧ᵀ public
    using (Gens; ⟦_⟧ₒ; module Interpret)

  ⟦_⟧ᴳ : Gens
  ⟦ contract s {S₁ = S₁} {S₂} {T} f₁ f₂ g ⟧ᴳ (x , y) =
    Einsum.contract f₁ f₂ g (x ∘ encode ⌜ S₁ ⌝) (y ∘ encode ⌜ S₂ ⌝) ∘ decode ⌜ T ⌝
    where module Einsum = Linear.Einsum.Base (R s)

  open Interpret ⟦_⟧ᴳ public

------------------------------------------------------------------------
-- MLIR printing

open import Codegen.Emit using (PrintGen; showScalar; showTy)
open import Signature.Arith using (isFloat; literal)

iterators : ∀ {Z T} → Z ⇒ⁱ T → List String
iterators {Z} g =
  List.map (λ i → if i ∈ᵇ results g then "\"parallel\"" else "\"reduction\"") (upTo (rank Z))

printLinalg : PrintGen Linalg
printLinalg (contract s {S₁ = S₁} {S₂} {T} f₁ f₂ g) (‵ x , ‵ y) (‵ r) =
    (r <> "_init = tensor.empty() : " <> tO)
  ∷ (r <> "_zero = arith.constant " <> literal s 0 <> " : " <> sc)
  ∷ (r <> "_fill = linalg.fill ins(" <> r <> "_zero : " <> sc <> ") outs("
       <> r <> "_init : " <> tO <> ") -> " <> tO)
  ∷ (r <> " = linalg.generic {indexing_maps = ["
       <> affineMap f₁ <> ", " <> affineMap f₂ <> ", " <> affineMap g
       <> "], iterator_types = [" <> intersperse ", " (iterators g) <> "]} ins("
       <> x <> ", " <> y <> " : " <> showTy (TTy S₁ s) <> ", " <> showTy (TTy S₂ s)
       <> ") outs(" <> r <> "_fill : " <> tO <> ") {")
  ∷ ("^bb0(" <> r <> "_a: " <> sc <> ", " <> r <> "_b: " <> sc <> ", " <> r <> "_c: " <> sc <> "):")
  ∷ ("  " <> r <> "_p = arith.mul" <> sfx <> " " <> r <> "_a, " <> r <> "_b : " <> sc)
  ∷ ("  " <> r <> "_q = arith.add" <> sfx <> " " <> r <> "_c, " <> r <> "_p : " <> sc)
  ∷ ("  linalg.yield " <> r <> "_q : " <> sc)
  ∷ ("} -> " <> tO)
  ∷ []
  where
    sc  = showScalar s
    tO  = showTy (TTy T s)
    sfx = if isFloat s then "f" else "i"
