{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Max, as reductions use it and as an ordered field has it.
--
-- LOCAL STAND-IN (see Algebra.Ordered.Field), for the lattice and −∞
-- items of the agda-reals request.
--
-- Two structures, because they cannot live on one carrier: an ordered
-- field has no least element (b − 1 < b), but a max-reduction needs a
-- unit −∞ (MLIR fills with -inf).
--
--   IsMaxMonoid ≈ ⊔ ⊥   max with a bottom: a commutative idempotent
--                        monoid (bounded join-semilattice).  Floats are
--                        a model (ignoring NaN), as are the extended
--                        reals.  Max-reduction laws need only this (in
--                        fact only its monoid part, Linear.Prod.Fold).
--   IsOrderedMax F ⊔     the max of an ordered field: an upper bound,
--                        and z < x ⊔ y splits (constructive lub).
------------------------------------------------------------------------

module Algebra.Ordered.Max where

open import Algebra.Bundles using (Monoid)
open import Algebra.Core using (Op₂)
open import Algebra.Structures using (IsIdempotentCommutativeMonoid)
open import Data.Sum.Base using (_⊎_)
import Level
open import Relation.Binary.Core using (Rel)

open import Algebra.Ordered.Field using (OrderedHeytingField)

------------------------------------------------------------------------
-- Max with a bottom

module _ {c ℓ} {A : Set c} (_≈_ : Rel A ℓ) (_⊔_ : Op₂ A) (⊥ : A) where

  record IsMaxMonoid : Set (c Level.⊔ ℓ) where
    field
      isIdempotentCommutativeMonoid : IsIdempotentCommutativeMonoid _≈_ _⊔_ ⊥

    open IsIdempotentCommutativeMonoid isIdempotentCommutativeMonoid public

    monoid : Monoid c ℓ
    monoid = record { isMonoid = isMonoid }

------------------------------------------------------------------------
-- The max of an ordered field

module _ {c ℓ₁ ℓ₂} (F : OrderedHeytingField c ℓ₁ ℓ₂) where
  open OrderedHeytingField F
  open import Algebra.Ordered.Field.Properties F using (_≤_)

  record IsOrderedMax (_⊔ᶠ_ : Op₂ Carrier) : Set (c Level.⊔ ℓ₁ Level.⊔ ℓ₂) where
    field
      ⊔-cong  : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → (x ⊔ᶠ y) ≈ (x′ ⊔ᶠ y′)
      x≤x⊔y   : ∀ x y → x ≤ (x ⊔ᶠ y)
      y≤x⊔y   : ∀ x y → y ≤ (x ⊔ᶠ y)
      <-⊔     : ∀ {x y z} → z < (x ⊔ᶠ y) → z < x ⊎ z < y
