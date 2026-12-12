{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Ordered Heyting fields and exponentials, over setoids.
--
-- LOCAL STAND-IN.  These are the abstract concepts requested from
-- agda-reals (setoid-level structures, kept apart from constructions).
-- When agda-reals provides them, this module and
-- Algebra.Ordered.Field.Properties are replaced by re-exports of its
-- definitions; nothing else in agda-mlir names their fields directly.
--
-- An ordered Heyting field extends stdlib's IsHeytingField (a
-- commutative ring with a tight apartness, x # 0 ⇔ x invertible) with
-- a strict order in the sense of Troelstra–van Dalen / Bridges:
-- asymmetric, cotransitive, inducing the apartness, 0 < 1, translation
-- invariant, and closed under products of positives.  x ≤ y is
-- ¬ (y < x) (Properties).
--
-- An exponential is a positive, monotone map turning + into ·.  It is
-- a structure, not a construction: the series exp of a Cauchy-complete
-- Archimedean field is one model, float exp (up to rounding) another.
------------------------------------------------------------------------

module Algebra.Ordered.Field where

open import Algebra.Apartness.Structures using (IsHeytingField)
open import Algebra.Bundles using (Semiring; CommutativeRing)
open import Algebra.Bundles.Raw using (RawSemiring)
open import Algebra.Core using (Op₁; Op₂)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (_⊎_)
open import Level using (_⊔_; suc)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Definitions using (_Respects₂_)

------------------------------------------------------------------------
-- Structures

module _ {c ℓ₁ ℓ₂} {A : Set c} (_≈_ : Rel A ℓ₁) (_#_ _<_ : Rel A ℓ₂)
         (_+_ _*_ : Op₂ A) (-_ : Op₁ A) (0# 1# : A) where

  record IsOrderedHeytingField : Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
    field
      isHeytingField : IsHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1#
      <-asym         : ∀ {x y} → x < y → y < x → ⊥
      <-cotrans      : ∀ {x y} → x < y → ∀ z → x < z ⊎ z < y
      <-resp-≈       : _<_ Respects₂ _≈_
      #⇒<            : ∀ {x y} → x # y → x < y ⊎ y < x
      <⇒#            : ∀ {x y} → x < y → x # y
      0<1            : 0# < 1#
      +-monoʳ-<      : ∀ {x y} z → x < y → (x + z) < (y + z)
      *-pos          : ∀ {x y} → 0# < x → 0# < y → 0# < (x * y)

    open IsHeytingField isHeytingField public

module _ {c ℓ₁ ℓ₂} {A : Set c} (_≈_ : Rel A ℓ₁) (_<_ : Rel A ℓ₂)
         (_+_ _*_ : Op₂ A) (0# 1# : A) where

  record IsExp (exp : Op₁ A) : Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
    field
      exp-cong : ∀ {x y} → x ≈ y → exp x ≈ exp y
      exp-0    : exp 0# ≈ 1#
      exp-+    : ∀ x y → exp (x + y) ≈ (exp x * exp y)
      exp-pos  : ∀ x → 0# < exp x
      exp-mono : ∀ {x y} → x < y → exp x < exp y

------------------------------------------------------------------------
-- Bundles

record OrderedHeytingField c ℓ₁ ℓ₂ : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₂)) where
  infix  8 -_
  infixl 7 _*_
  infixl 6 _+_
  infix  4 _≈_ _#_ _<_
  field
    Carrier : Set c
    _≈_     : Rel Carrier ℓ₁
    _#_ _<_ : Rel Carrier ℓ₂
    _+_ _*_ : Op₂ Carrier
    -_      : Op₁ Carrier
    0# 1#   : Carrier
    isOrderedHeytingField : IsOrderedHeytingField _≈_ _#_ _<_ _+_ _*_ -_ 0# 1#

  open IsOrderedHeytingField isOrderedHeytingField public

  commutativeRing : CommutativeRing c ℓ₁
  commutativeRing = record { isCommutativeRing = isCommutativeRing }

  open CommutativeRing commutativeRing public using (semiring)

  rawSemiring : RawSemiring c ℓ₁
  rawSemiring = Semiring.rawSemiring semiring

record Exponential {c ℓ₁ ℓ₂} (F : OrderedHeytingField c ℓ₁ ℓ₂) : Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
  open OrderedHeytingField F
  field
    exp   : Op₁ Carrier
    isExp : IsExp _≈_ _<_ _+_ _*_ 0# 1# exp

  open IsExp isExp public
