{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Named-axis einsum: checks by computation.
------------------------------------------------------------------------

module Examples.Einsum where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.String.Base using (String)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Syntax.Ty
open import Linear.Index
open import Linear.Index.Affine using (_⇒ᵃ_; unit; ax; _,_)
import Linear.Einsum.Spec as Spec
open import Signature.Linalg using (mapReduce; sumᶜ; mulBody; _∷_; [])
open import Signature.Linalg.Einsum using (einsum; einsumˢ; Ok; outShapeOf; planOf)
open import Signature.Linalg.Named using (matmul; transpose)

private
  M₂₃ M₃₄ : Prod
  M₂₃ = ι 2 ⊗ ι 3
  M₃₄ = ι 3 ⊗ ι 4

-- Output shapes.
_ : outShapeOf "ij,jk->ik" (M₂₃ ∷ M₃₄ ∷ []) ≡ ι 2 ⊗ ι 4
_ = refl

_ : outShapeOf "ij->ji" (M₂₃ ∷ []) ≡ ι 3 ⊗ ι 2
_ = refl

_ : outShapeOf "i,i->" (ι 5 ∷ ι 5 ∷ []) ≡ 𝟏
_ = refl

_ : outShapeOf "bij,bjk->bik" (ι 7 ⊗ M₂₃ ∷ ι 7 ⊗ M₃₄ ∷ []) ≡ ι 7 ⊗ ι 2 ⊗ ι 4
_ = refl

-- Matmul: iteration space (i ⊗ k) ⊗ j, j reduced; the generator
-- written by hand.
_ : einsum f32 "ij,jk->ik" (M₂₃ ∷ M₃₄ ∷ [])
  ≡ mapReduce f32 sumᶜ {(ι 2 ⊗ ι 4) ⊗ ι 3}
      ((ax (left (left here)) , ax (right here)) ∷ (ax (right here) , ax (left (right here))) ∷ [])
      π₁ⁱ
      (mulBody f32)
_ = refl

-- The closed and the sized forms agree, and the named op is the same.
_ : einsum f32 "ij,jk->ik" (M₂₃ ∷ M₃₄ ∷ []) ≡ matmul f32 2 3 4
_ = refl

_ : einsum i64 "ij->ji" (M₂₃ ∷ []) ≡ transpose i64 2 3
_ = refl

-- The affine maps MLIR sees.
private
  env : Spec.Sizes
  env = ('i' , 2) ∷ ('j' , 3) ∷ ('k' , 4) ∷ []

  maps : ∀ {Z Ss} → Spec.Maps Z Ss → List String
  maps Spec.[]       = []
  maps (f Spec.∷ fs) = affineMap f ∷ maps fs

_ : maps (planOf f32 "ij,jk->ik" env tt)
  ≡ "affine_map<(d0, d1, d2) -> (d0, d2)>" ∷ "affine_map<(d0, d1, d2) -> (d2, d1)>" ∷ []
_ = refl

_ : affineMap (π₁ⁱ {ι 2 ⊗ ι 4} {ι 3}) ≡ "affine_map<(d0, d1, d2) -> (d0, d1)>"
_ = refl

-- Rejected: inner sizes differ; wrong arity; repeated output letter;
-- output letter in no input; no arrow.
_ : Ok f32 "ij,jk->ik" (M₂₃ ∷ ι 4 ⊗ ι 5 ∷ []) ≡ false
_ = refl

_ : Ok f32 "ijk,jk->ik" (M₂₃ ∷ M₃₄ ∷ []) ≡ false
_ = refl

_ : Ok f32 "ij->ii" (ι 3 ⊗ ι 3 ∷ []) ≡ false
_ = refl

_ : Ok f32 "ij->iz" (M₂₃ ∷ []) ≡ false
_ = refl

_ : Ok f32 "ij" (M₂₃ ∷ []) ≡ false
_ = refl

-- Accepted: diagonal, trace, batch matmul.
_ : Ok i32 "ii->i" (ι 3 ⊗ ι 3 ∷ []) ≡ true
_ = refl

_ : Ok i32 "ii->" (ι 3 ⊗ ι 3 ∷ []) ≡ true
_ = refl

_ : Ok f64 "bij,bjk->bik" (ι 7 ⊗ M₂₃ ∷ ι 7 ⊗ M₃₄ ∷ []) ≡ true
_ = refl
