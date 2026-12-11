{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Reference semantics: the target category is Sets, base types are
-- interpreted over the carrier of a *raw* semiring R.  Raw means no
-- laws: definitions live here, theorems quantify over lawful
-- structures elsewhere.  Instantiating R at Float gives a test oracle
-- (with no postulated laws: emitted code, like this oracle, is only
-- correct up to floating-point effects).
------------------------------------------------------------------------

open import Algebra.Bundles.Raw using (RawSemiring)

module Semantics.Reference {c ℓ} (R : RawSemiring c ℓ) where

open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Category.Monoidal.Instance.Sets using (module Product)
open import Data.Nat.Base using (ℕ; zero; suc)
import Level

open import Syntax.Ty
open import Semantics.Tensor using (Tensor)

open RawSemiring R

RefCC : CartesianCategory (Level.suc c) c c
RefCC = record { U = Sets c ; cartesian = Product.Sets-is }

-- All scalar types share the carrier for now; a per-scalar family of
-- structures (integers vs floats) comes with M2.
⟦_⟧ᵀ : Ty → Set c
⟦ scalar _    ⟧ᵀ = Carrier
⟦ tensor ns _ ⟧ᵀ = Tensor ns Carrier

-- Numeric literals.
fromℕ : ℕ → Carrier
fromℕ zero          = 0#
fromℕ (suc zero)    = 1#
fromℕ (suc (suc n)) = 1# + fromℕ (suc n)
