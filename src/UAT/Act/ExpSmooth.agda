{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- exp is a universal activation (UAT.md, phase 7, step 9), by
-- UAT.Act.Smooth: every derivative of exp is exp (agda-reals'
-- Derivative.Exp, on every interval), and exp 0 = 1 # 0.
--
--   exp-uat   IsArchimedean → ∀ d l u → Shallow-UAT exp d l u
--             (for a natural exponential exp; no completeness)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module UAT.Act.ExpSmooth
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (N : IsNaturalExp F exp) where

open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsNaturalExp N using (isExp; exp-cong)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-#0)
open import Data.Real.Abstract.Derivative.Exp F L using (exp-derivative)

open import UAT.Act.Base F L using (Shallow-UAT)
open import UAT.Act.Smooth F L using (smooth-nonpoly-∞; smooth-uat)

exp-uat : IsArchimedean → ∀ d l u → Shallow-UAT exp d l u
exp-uat arch =
  smooth-uat arch exp exp-cong
    (smooth-nonpoly-∞ (λ _ → exp) 0# ≡.refl (λ _ l u → exp-derivative N arch l u) (λ _ → exp-#0 0#))
