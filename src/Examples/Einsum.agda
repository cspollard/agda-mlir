{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Named-axis einsum: checks by computation.
------------------------------------------------------------------------

module Examples.Einsum where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Syntax.Ty
open import Linear.Index
open import Linear.Einsum.Spec as Spec using (plan; mkPlan; outShape)
open import Signature.Linalg using (mapReduce; sumᶜ; mulBody; _∷_; [])
open import Signature.Linalg.Einsum using (einsum; Ok)

private
  M₂₃ M₃₄ : Prod
  M₂₃ = ι 2 ⊗ ι 3
  M₃₄ = ι 3 ⊗ ι 4

-- Output shapes.
_ : outShape "ij,jk->ik" (M₂₃ ∷ M₃₄ ∷ []) ≡ ι 2 ⊗ ι 4
_ = refl

_ : outShape "ij->ji" (M₂₃ ∷ []) ≡ ι 3 ⊗ ι 2
_ = refl

_ : outShape "i,i->" (ι 5 ∷ ι 5 ∷ []) ≡ 𝟏
_ = refl

_ : outShape "bij,bjk->bik" (ι 7 ⊗ M₂₃ ∷ ι 7 ⊗ M₃₄ ∷ []) ≡ ι 7 ⊗ ι 2 ⊗ ι 4
_ = refl

-- Matmul: iteration space (i, k, j), j reduced; the same generator as
-- the hand-written one.
_ : einsum f32 "ij,jk->ik" (M₂₃ ∷ M₃₄ ∷ [])
  ≡ mapReduce f32 sumᶜ {ι 2 ⊗ ι 4 ⊗ ι 3}
      ((ax (left here) , ax (right (right here))) ∷ (ax (right (right here)) , ax (right (left here))) ∷ [])
      (ax (left here) , ax (right (left here)))
      (mulBody f32)
_ = refl

-- The affine maps MLIR sees.
private
  maps : ∀ {Ss T} → Spec.Plan Ss T → String ∧ String ∧ String
  maps (mkPlan Z (f Spec.∷ (g Spec.∷ _)) o) = affineMap f , affineMap g , affineMap o
  maps _ = "" , "" , ""

_ : Data.Maybe.Base.map maps (plan "ij,jk->ik" (M₂₃ ∷ M₃₄ ∷ []))
  ≡ just ( "affine_map<(d0, d1, d2) -> (d0, d2)>"
         , "affine_map<(d0, d1, d2) -> (d2, d1)>"
         , "affine_map<(d0, d1, d2) -> (d0, d1)>")
_ = refl

-- Rejected: inner sizes differ; wrong arity; repeated output letter;
-- output letter not in any input; no arrow.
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

-- Accepted: diagonal, trace, transpose, batch matmul.
_ : Ok i32 "ii->i" (ι 3 ⊗ ι 3 ∷ []) ≡ true
_ = refl

_ : Ok i32 "ii->" (ι 3 ⊗ ι 3 ∷ []) ≡ true
_ = refl

_ : Ok f64 "bij,bjk->bik" (ι 7 ⊗ M₂₃ ∷ ι 7 ⊗ M₃₄ ∷ []) ≡ true
_ = refl
