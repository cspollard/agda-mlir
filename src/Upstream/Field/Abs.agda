{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Field.Abs (UPSTREAM.md).
-- Same parameters as the target module.
--
--   convex   a convex combination of two ε-bounded values is ε-bounded
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Field.Abs
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣+∣≤; ∣*∣≤; ∣∣≤-nonneg; ≤⇒0≤-)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

convex : ∀ {ρ p q ε} → 0# ≤ ρ → ρ ≤ 1# → ∣ p ∣ ≤ ε → ∣ q ∣ ≤ ε →
         ∣ ((1# - ρ) * p) + (ρ * q) ∣ ≤ ε
convex {ρ} {p} {q} {ε} 0≤ρ ρ≤1 p≤ q≤ =
  ≤-respʳ-≈ (solve 2 (λ ρ ε → (con (+ 1) :- ρ) :* ε :+ ρ :* ε := ε) refl ρ ε)
    (∣+∣≤ (∣*∣≤ (∣∣≤-nonneg (≤⇒0≤- ρ≤1)) p≤) (∣*∣≤ (∣∣≤-nonneg 0≤ρ) q≤))
