{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Order.Properties
-- (UPSTREAM.md): case splits on a pseudo-order under double negation.
-- x ≤ y is ¬ (y < x), so a ≤ goal may use a ¬¬ hypothesis; together
-- they split on the order wherever the goal is a ≤ (UAT.md §1).
--
--   ≤⊎>-¬¬   ¬¬ (x ≤ y ⊎ y < x)
--   ¬¬-≤     ¬¬ P → (P → x ≤ y) → x ≤ y
------------------------------------------------------------------------

open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Order.Structures using (IsPseudoOrder)

module Upstream.Order.Properties
  {a ℓ ℓ₂} {A : Set a} {_≈_ : Rel A ℓ} {_<_ : Rel A ℓ₂}
  (P : IsPseudoOrder _≈_ _<_) where

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Negation using (DoubleNegation)

open IsPseudoOrder P using (_≤_)

≤⊎>-¬¬ : ∀ x y → DoubleNegation (x ≤ y ⊎ y < x)
≤⊎>-¬¬ x y k = k (inj₁ (λ y<x → k (inj₂ y<x)))

¬¬-≤ : ∀ {p} {Q : Set p} {x y} → DoubleNegation Q → (Q → x ≤ y) → x ≤ y
¬¬-≤ nnq f y<x = nnq (λ q → f q y<x)
