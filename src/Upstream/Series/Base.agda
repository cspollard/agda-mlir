{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Series.Base (UPSTREAM.md).
-- Same parameters as the target module.
--
--   Σ-swap   finite double sums commute
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Series.Base
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base using (ℕ; zero; suc)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-zero; Σ-+)

Σ-swap : ∀ (f : ℕ → ℕ → A) m n →
         (Σ[< m ] λ i → Σ[< n ] f i) ≈ (Σ[< n ] λ j → Σ[< m ] λ i → f i j)
Σ-swap f zero    n = sym (Σ-zero n)
Σ-swap f (suc m) n =
  trans (+-cong (Σ-swap f m n) refl) (sym (Σ-+ (λ j → Σ[< m ] λ i → f i j) (f m) n))
