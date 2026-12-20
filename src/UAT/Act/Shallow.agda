{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Shallow universality in every dimension (UAT.md, phase 7, step 5).
--
--   relu-uat-all       IsArchimedean → ∀ d l u → ReLU-UAT d l u: phase 0's
--                      statement in full (ridge-uat with phase 1's relu-uat)
--   shallow-uat        ApproxReLU σ → ∀ d l u → Shallow-UAT σ d l u, for σ
--                      respecting ≈ (UAT.Act.Transfer's shallow-transfer)
--   relu-like-shallow, leaky-shallow, sigmoidal-shallow
--                      the activations of UAT.Act.ReLULike and
--                      UAT.Act.Sigmoidal
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Shallow
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)

open import UAT.Net.Shallow F L using (ReLU-UAT; relu)
open import UAT.ReLU.Interval F L using (relu-uat; relu-cong)
open import UAT.Act.Base F L using (Shallow-UAT; Cong; ApproxReLU)
open import UAT.Act.Transfer F L using (shallow-transfer)
open import UAT.Act.Ridge F L using (ridge-uat)
open import UAT.Act.ReLULike F L using (ReLULike; Leaky; relu-like-approx; leaky-approx)
open import UAT.Act.Sigmoidal F L using (Sigmoidal; sigmoidal-approx)

-- Phase 0's statement, in every dimension.
relu-uat-all : IsArchimedean → ∀ d l u → ReLU-UAT d l u
relu-uat-all arch = ridge-uat arch relu (λ e → relu-cong e) (relu-uat arch)

module _ (arch : IsArchimedean) (σ : Op₁ A) (cσ : Cong σ) where

  -- Whatever approximates relu on every [−R, R] is universal in every dimension.
  shallow-uat : ApproxReLU σ → ∀ d l u → Shallow-UAT σ d l u
  shallow-uat apx d l u = shallow-transfer σ cσ arch apx d l u (relu-uat-all arch d l u)

  relu-like-shallow : ∀ {C} → ReLULike C σ → ∀ d l u → Shallow-UAT σ d l u
  relu-like-shallow h = shallow-uat (relu-like-approx arch h)

  leaky-shallow : ∀ {α} (p : (1# - (α * α)) # 0#) → Leaky α σ → ∀ d l u → Shallow-UAT σ d l u
  leaky-shallow p h = shallow-uat (leaky-approx p h)

  sigmoidal-shallow : Sigmoidal σ → ∀ d l u → Shallow-UAT σ d l u
  sigmoidal-shallow S = shallow-uat (sigmoidal-approx arch σ S)
