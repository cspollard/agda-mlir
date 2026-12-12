{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Lawful models of the real operations at a scalar type.
--
-- The reference semantics takes a semiring per scalar and total
-- operations − ÷ ⊔ e^ (Signature.Real.RealOps), as floats have.  At a
-- float scalar s, a model is lawful when
--
--   * its semiring is (the semiring of) an ordered Heyting field,
--   * e^ is an exponential for it,
--   * x − y ≈ x + (− y), and
--   * ÷ divides: (x ÷ y) · y ≈ x whenever y # 0;
--
-- and its max-reductions are lawful (LawfulMax) when ⊔ with −∞ is a
-- bounded join-semilattice.
--
-- Total division is unconstrained at y ≈ 0, as for floats.  Rewrites
-- proven against a lawful model hold for any such model, e.g. the
-- reals (agda-reals) once it provides these structures; for floats
-- they hold up to rounding.
------------------------------------------------------------------------

module Semantics.Lawful where

open import Algebra.Bundles using (Semiring)
open import Algebra.Core using (Op₁)
open import Level using (_⊔_; suc)
open import Relation.Binary.Core using (Rel)

open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Algebra.Ordered.Field using (IsOrderedHeytingField; IsExp; OrderedHeytingField; Exponential)
open import Algebra.Ordered.Max using (IsMaxMonoid)

record LawfulReal {c ℓ} (Rs : Scalar → Semiring c ℓ)
                  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
                  (s : Scalar) ℓ₂ : Set (c ⊔ ℓ ⊔ suc ℓ₂) where
  open Semiring (Rs s)
  private module O = RealOps ops
  infix 4 _#_ _<_
  infix 8 -_
  field
    _#_ _<_ : Rel Carrier ℓ₂
    -_      : Op₁ Carrier
    isOrderedHeytingField : IsOrderedHeytingField _≈_ _#_ _<_ _+_ _*_ -_ 0# 1#
    isExp   : IsExp _≈_ _<_ _+_ _*_ 0# 1# (O.e^ s)
    −-def   : ∀ x y → O._−_ s x y ≈ x + - y
    ÷-def   : ∀ x {y} → y # 0# → O._÷_ s x y * y ≈ x

  field′ : OrderedHeytingField c ℓ ℓ₂
  field′ = record { isOrderedHeytingField = isOrderedHeytingField }

  exponential : Exponential field′
  exponential = record { isExp = isExp }

-- Max-reductions: ⊔ with the unit −∞ is a bounded join-semilattice.
-- (Separate from LawfulReal: an ordered field has no least element, so
-- a model has −∞ on a carrier where the field laws hold away from it,
-- as for floats or the extended reals.)
record LawfulMax {c ℓ} (Rs : Scalar → Semiring c ℓ)
                 (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
                 (s : Scalar) : Set (c ⊔ ℓ) where
  open Semiring (Rs s)
  private module O = RealOps ops
  field
    isMaxMonoid : IsMaxMonoid _≈_ (O._⊔_ s) (O.-∞ s)

  open IsMaxMonoid isMaxMonoid public using (monoid)
