{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Finite sums over shapes and the Kronecker delta: the definitions,
-- which need only raw semiring operations.  Laws: Linear.Sum.
------------------------------------------------------------------------

open import Algebra.Bundles.Raw using (RawSemiring)

module Linear.Sum.Base {c ℓ} (R : RawSemiring c ℓ) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)

open import Linear.Shape

open RawSemiring R

∑ᶠ : ∀ n → (Fin n → Carrier) → Carrier
∑ᶠ zero    f = 0#
∑ᶠ (suc n) f = f zero + ∑ᶠ n (f ∘ suc)

∑ : ∀ S → (Pos S → Carrier) → Carrier
∑ 𝟘       f = 0#
∑ 𝟏       f = f tt
∑ (ι n)   f = ∑ᶠ n f
∑ (S ⊗ T) f = ∑ S (λ s → ∑ T (λ t → f (s , t)))
∑ (S ⊕ T) f = ∑ S (f ∘ inj₁) + ∑ T (f ∘ inj₂)

δᶠ : ∀ {n} → Fin n → Fin n → Carrier
δᶠ zero    zero    = 1#
δᶠ zero    (suc j) = 0#
δᶠ (suc i) zero    = 0#
δᶠ (suc i) (suc j) = δᶠ i j

δ : ∀ S → Pos S → Pos S → Carrier
δ 𝟏       _        _        = 1#
δ (ι n)   i        j        = δᶠ i j
δ (S ⊗ T) (a , b)  (c , d)  = δ S a c * δ T b d
δ (S ⊕ T) (inj₁ a) (inj₁ c) = δ S a c
δ (S ⊕ T) (inj₁ a) (inj₂ d) = 0#
δ (S ⊕ T) (inj₂ b) (inj₁ c) = 0#
δ (S ⊕ T) (inj₂ b) (inj₂ d) = δ T b d


------------------------------------------------------------------------
-- Sums of pointwise-equal summands are equal (no laws needed).

open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂)

∑ᶠ-cong≡ : ∀ n {f g : Fin n → Carrier} → (∀ i → f i ≡ g i) → ∑ᶠ n f ≡ ∑ᶠ n g
∑ᶠ-cong≡ zero    e = refl
∑ᶠ-cong≡ (suc n) e = cong₂ _+_ (e zero) (∑ᶠ-cong≡ n (λ i → e (suc i)))

∑-cong≡ : ∀ S {f g : Pos S → Carrier} → (∀ p → f p ≡ g p) → ∑ S f ≡ ∑ S g
∑-cong≡ 𝟘       e = refl
∑-cong≡ 𝟏       e = e tt
∑-cong≡ (ι n)   e = ∑ᶠ-cong≡ n e
∑-cong≡ (S ⊗ T) e = ∑-cong≡ S (λ s → ∑-cong≡ T (λ t → e (s , t)))
∑-cong≡ (S ⊕ T) e = cong₂ _+_ (∑-cong≡ S (λ s → e (inj₁ s))) (∑-cong≡ T (λ t → e (inj₂ t)))
