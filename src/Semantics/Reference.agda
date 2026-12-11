{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Reference semantics: the target category is Sets, and each scalar
-- type s is interpreted over the carrier of a *raw* semiring R s.  Raw means no
-- laws: definitions live here, theorems quantify over lawful
-- structures elsewhere.  Instantiating R at Float gives a test oracle
-- (with no postulated laws: emitted code, like this oracle, is only
-- correct up to floating-point effects).
------------------------------------------------------------------------

open import Algebra.Bundles.Raw using (RawSemiring)
open import Syntax.Ty

module Semantics.Reference {c ℓ} (R : Scalar → RawSemiring c ℓ) where

open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Category.Monoidal.Instance.Sets using (module Product)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Binary.Base using (ℕᵇ; zero; 2[1+_]; 1+[2_]) renaming (fromℕ to toℕᵇ)
import Level

open import Semantics.Tensor using (Tensor)

RefCC : CartesianCategory (Level.suc c) c c
RefCC = record { U = Sets c ; cartesian = Product.Sets-is }

module R (s : Scalar) = RawSemiring (R s)

-- The carrier of each scalar type.
Car : Scalar → Set c
Car s = R.Carrier s

⟦_⟧ᵀ : Ty → Set c
⟦ scalar s    ⟧ᵀ = Car s
⟦ tensor ns s ⟧ᵀ = Tensor ns (Car s)

-- Numeric literals, meaningful in any semiring: n is read in binary,
-- by doubling (x + x), so a literal costs O(log n) operations.  In a
-- lawful semiring this equals 1# + ⋯ + 1#.
-- (double is a function, not a `let`: Agda's let is substitution, and
-- would compute x twice, making literals linear-time again.)
double : ∀ s → Car s → Car s
double s x = R._+_ s x x

fromℕᵇ : ∀ s → ℕᵇ → Car s
fromℕᵇ s zero     = R.0# s
fromℕᵇ s 2[1+ b ] = double s (R._+_ s (R.1# s) (fromℕᵇ s b))
fromℕᵇ s 1+[2 b ] = R._+_ s (R.1# s) (double s (fromℕᵇ s b))

fromℕ : ∀ s → ℕ → Car s
fromℕ s n = fromℕᵇ s (toℕᵇ n)
