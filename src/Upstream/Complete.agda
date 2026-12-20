{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Complete (UPSTREAM.md).
-- Same parameters as the target module.
--
--   Within-all⇒≈   in an Archimedean field, values within every
--                  1/(n+1) of each other are equal (limit-unique for a
--                  constant sequence)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

module Upstream.Complete
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_) where

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; Within; mkWithin; limit-unique)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])

Within-all⇒≈ : IsArchimedean → ∀ {x y} → (∀ n → Within 1/[1+ n ] x y) → x ≈ y
Within-all⇒≈ arch {x} {y} w =
  sym (limit-unique arch {λ _ → x} w (λ n → mkWithin (z n) (z n)))
  where z = λ n → ≤-respˡ-≈ (sym (-‿inverseʳ x)) (0≤1/[1+] n)
