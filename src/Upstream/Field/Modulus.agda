{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Field.Modulus (UPSTREAM.md).
-- Same parameters as the target module.
--
--   *1/[1+]-⊗≤   c ≤ k  ⇒  c · 1/[1+ n ⊗ k ] ≤ 1/[1+ n ]: a quantity
--                bounded by a natural number is made small by the
--                modulus n ⊗ k
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

module Upstream.Field.Modulus
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_) where

open import Data.Nat.Base as ℕ using (ℕ; suc)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg)
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; fromℕ≤suc; 1/[1+]-⊗)

*1/[1+]-⊗≤ : ∀ {c} k n → c ≤ fromℕ k → (c * 1/[1+ n ⊗ k ]) ≤ 1/[1+ n ]
*1/[1+]-⊗≤ {c} k n c≤k =
  ≤-respʳ-≈ (1/[1+]-⊗ n k)
            (*-mono-≤-nonneg (0≤1/[1+] (n ⊗ k)) (≤-trans c≤k (fromℕ≤suc k)))
