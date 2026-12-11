{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Finite sums over shapes, and the Kronecker delta, in a semiring.
--
-- ∑ is defined by recursion on the shape, so ∑ over S ⊗ T is the
-- iterated sum and ∑ over S ⊕ T is the sum of the two parts, by
-- computation.  The laws (congruence, linearity, Fubini, delta) are
-- what make matrices over R a category (Linear.Lin).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)

module Linear.Sum {c ℓ} (R : Semiring c ℓ) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)

open import Linear.Shape

open Semiring R hiding (zero)
open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup
  using (interchange)
open import Relation.Binary.Reasoning.Setoid setoid

------------------------------------------------------------------------
-- Sums

∑ᶠ : ∀ n → (Fin n → Carrier) → Carrier
∑ᶠ zero    f = 0#
∑ᶠ (suc n) f = f zero + ∑ᶠ n (f ∘ suc)

∑ : ∀ S → (Pos S → Carrier) → Carrier
∑ 𝟘       f = 0#
∑ 𝟏       f = f tt
∑ (ι n)   f = ∑ᶠ n f
∑ (S ⊗ T) f = ∑ S (λ s → ∑ T (λ t → f (s , t)))
∑ (S ⊕ T) f = ∑ S (f ∘ inj₁) + ∑ T (f ∘ inj₂)

------------------------------------------------------------------------
-- Congruence

∑ᶠ-cong : ∀ n {f g : Fin n → Carrier} → (∀ i → f i ≈ g i) → ∑ᶠ n f ≈ ∑ᶠ n g
∑ᶠ-cong zero    eq = refl
∑ᶠ-cong (suc n) eq = +-cong (eq zero) (∑ᶠ-cong n (eq ∘ suc))

∑-cong : ∀ S {f g : Pos S → Carrier} → (∀ p → f p ≈ g p) → ∑ S f ≈ ∑ S g
∑-cong 𝟘       eq = refl
∑-cong 𝟏       eq = eq tt
∑-cong (ι n)   eq = ∑ᶠ-cong n eq
∑-cong (S ⊗ T) eq = ∑-cong S (λ s → ∑-cong T (λ t → eq (s , t)))
∑-cong (S ⊕ T) eq = +-cong (∑-cong S (eq ∘ inj₁)) (∑-cong T (eq ∘ inj₂))

------------------------------------------------------------------------
-- Zero

∑ᶠ-0 : ∀ n → ∑ᶠ n (λ _ → 0#) ≈ 0#
∑ᶠ-0 zero    = refl
∑ᶠ-0 (suc n) = trans (+-congˡ (∑ᶠ-0 n)) (+-identityʳ 0#)

∑-0 : ∀ S → ∑ S (λ _ → 0#) ≈ 0#
∑-0 𝟘       = refl
∑-0 𝟏       = refl
∑-0 (ι n)   = ∑ᶠ-0 n
∑-0 (S ⊗ T) = trans (∑-cong S (λ _ → ∑-0 T)) (∑-0 S)
∑-0 (S ⊕ T) = trans (+-cong (∑-0 S) (∑-0 T)) (+-identityʳ 0#)

-- Summing a function that is pointwise zero.
∑-zero : ∀ S {f : Pos S → Carrier} → (∀ p → f p ≈ 0#) → ∑ S f ≈ 0#
∑-zero S eq = trans (∑-cong S eq) (∑-0 S)

------------------------------------------------------------------------
-- Additivity

∑ᶠ-+ : ∀ n (f g : Fin n → Carrier) →
       ∑ᶠ n (λ i → f i + g i) ≈ ∑ᶠ n f + ∑ᶠ n g
∑ᶠ-+ zero    f g = sym (+-identityʳ 0#)
∑ᶠ-+ (suc n) f g = begin
  (f zero + g zero) + ∑ᶠ n (λ i → f (suc i) + g (suc i))
    ≈⟨ +-congˡ (∑ᶠ-+ n (f ∘ suc) (g ∘ suc)) ⟩
  (f zero + g zero) + (∑ᶠ n (f ∘ suc) + ∑ᶠ n (g ∘ suc))
    ≈⟨ interchange _ _ _ _ ⟩
  (f zero + ∑ᶠ n (f ∘ suc)) + (g zero + ∑ᶠ n (g ∘ suc))  ∎

∑-+ : ∀ S (f g : Pos S → Carrier) → ∑ S (λ p → f p + g p) ≈ ∑ S f + ∑ S g
∑-+ 𝟘       f g = sym (+-identityʳ 0#)
∑-+ 𝟏       f g = refl
∑-+ (ι n)   f g = ∑ᶠ-+ n f g
∑-+ (S ⊗ T) f g = begin
  ∑ S (λ s → ∑ T (λ t → f (s , t) + g (s , t)))
    ≈⟨ ∑-cong S (λ s → ∑-+ T (λ t → f (s , t)) (λ t → g (s , t))) ⟩
  ∑ S (λ s → ∑ T (λ t → f (s , t)) + ∑ T (λ t → g (s , t)))
    ≈⟨ ∑-+ S _ _ ⟩
  ∑ (S ⊗ T) f + ∑ (S ⊗ T) g  ∎
∑-+ (S ⊕ T) f g = trans (+-cong (∑-+ S _ _) (∑-+ T _ _)) (interchange _ _ _ _)

------------------------------------------------------------------------
-- Scalar multiplication distributes over sums

∑ᶠ-*ˡ : ∀ n x (f : Fin n → Carrier) → x * ∑ᶠ n f ≈ ∑ᶠ n (λ i → x * f i)
∑ᶠ-*ˡ zero    x f = zeroʳ x
∑ᶠ-*ˡ (suc n) x f =
  trans (distribˡ x _ _) (+-congˡ (∑ᶠ-*ˡ n x (f ∘ suc)))

∑ᶠ-*ʳ : ∀ n x (f : Fin n → Carrier) → ∑ᶠ n f * x ≈ ∑ᶠ n (λ i → f i * x)
∑ᶠ-*ʳ zero    x f = zeroˡ x
∑ᶠ-*ʳ (suc n) x f =
  trans (distribʳ x _ _) (+-congˡ (∑ᶠ-*ʳ n x (f ∘ suc)))

∑-*ˡ : ∀ S x (f : Pos S → Carrier) → x * ∑ S f ≈ ∑ S (λ p → x * f p)
∑-*ˡ 𝟘       x f = zeroʳ x
∑-*ˡ 𝟏       x f = refl
∑-*ˡ (ι n)   x f = ∑ᶠ-*ˡ n x f
∑-*ˡ (S ⊗ T) x f = trans (∑-*ˡ S x _) (∑-cong S (λ s → ∑-*ˡ T x _))
∑-*ˡ (S ⊕ T) x f = trans (distribˡ x _ _) (+-cong (∑-*ˡ S x _) (∑-*ˡ T x _))

∑-*ʳ : ∀ S x (f : Pos S → Carrier) → ∑ S f * x ≈ ∑ S (λ p → f p * x)
∑-*ʳ 𝟘       x f = zeroˡ x
∑-*ʳ 𝟏       x f = refl
∑-*ʳ (ι n)   x f = ∑ᶠ-*ʳ n x f
∑-*ʳ (S ⊗ T) x f = trans (∑-*ʳ S x _) (∑-cong S (λ s → ∑-*ʳ T x _))
∑-*ʳ (S ⊕ T) x f = trans (distribʳ x _ _) (+-cong (∑-*ʳ S x _) (∑-*ʳ T x _))

------------------------------------------------------------------------
-- Fubini: sums commute

∑ᶠ-comm : ∀ n T (f : Fin n → Pos T → Carrier) →
          ∑ᶠ n (λ i → ∑ T (f i)) ≈ ∑ T (λ t → ∑ᶠ n (λ i → f i t))
∑ᶠ-comm zero    T f = sym (∑-0 T)
∑ᶠ-comm (suc n) T f =
  trans (+-congˡ (∑ᶠ-comm n T (f ∘ suc))) (sym (∑-+ T _ _))

∑-comm : ∀ S T (f : Pos S → Pos T → Carrier) →
         ∑ S (λ s → ∑ T (f s)) ≈ ∑ T (λ t → ∑ S (λ s → f s t))
∑-comm 𝟘         T f = sym (∑-0 T)
∑-comm 𝟏         T f = refl
∑-comm (ι n)     T f = ∑ᶠ-comm n T f
∑-comm (S₁ ⊗ S₂) T f =
  trans (∑-cong S₁ (λ s₁ → ∑-comm S₂ T (λ s₂ → f (s₁ , s₂))))
        (∑-comm S₁ T (λ s₁ t → ∑ S₂ (λ s₂ → f (s₁ , s₂) t)))
∑-comm (S₁ ⊕ S₂) T f =
  trans (+-cong (∑-comm S₁ T (f ∘ inj₁)) (∑-comm S₂ T (f ∘ inj₂)))
        (sym (∑-+ T _ _))

------------------------------------------------------------------------
-- Kronecker delta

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

-- Sifting, delta on the left of the summand.

∑ᶠ-δˡ : ∀ n (a : Fin n) (f : Fin n → Carrier) → ∑ᶠ n (λ i → δᶠ a i * f i) ≈ f a
∑ᶠ-δˡ (suc n) zero f = begin
  1# * f zero + ∑ᶠ n (λ i → 0# * f (suc i))
    ≈⟨ +-cong (*-identityˡ _) (∑ᶠ-cong n (λ i → zeroˡ _)) ⟩
  f zero + ∑ᶠ n (λ _ → 0#)
    ≈⟨ +-congˡ (∑ᶠ-0 n) ⟩
  f zero + 0#
    ≈⟨ +-identityʳ _ ⟩
  f zero  ∎
∑ᶠ-δˡ (suc n) (suc a) f =
  trans (+-cong (zeroˡ _) (∑ᶠ-δˡ n a (f ∘ suc))) (+-identityˡ _)

∑-δˡ : ∀ S (a : Pos S) (f : Pos S → Carrier) → ∑ S (λ p → δ S a p * f p) ≈ f a
∑-δˡ 𝟏 a f = *-identityˡ _
∑-δˡ (ι n) a f = ∑ᶠ-δˡ n a f
∑-δˡ (S ⊗ T) (a , b) f = begin
  ∑ S (λ s → ∑ T (λ t → (δ S a s * δ T b t) * f (s , t)))
    ≈⟨ ∑-cong S (λ s → ∑-cong T (λ t → *-assoc _ _ _)) ⟩
  ∑ S (λ s → ∑ T (λ t → δ S a s * (δ T b t * f (s , t))))
    ≈⟨ ∑-cong S (λ s → sym (∑-*ˡ T _ _)) ⟩
  ∑ S (λ s → δ S a s * ∑ T (λ t → δ T b t * f (s , t)))
    ≈⟨ ∑-cong S (λ s → *-congˡ (∑-δˡ T b (λ t → f (s , t)))) ⟩
  ∑ S (λ s → δ S a s * f (s , b))
    ≈⟨ ∑-δˡ S a (λ s → f (s , b)) ⟩
  f (a , b)  ∎
∑-δˡ (S ⊕ T) (inj₁ a) f = begin
  ∑ S (λ s → δ S a s * f (inj₁ s)) + ∑ T (λ t → 0# * f (inj₂ t))
    ≈⟨ +-cong (∑-δˡ S a (f ∘ inj₁)) (∑-zero T (λ t → zeroˡ _)) ⟩
  f (inj₁ a) + 0#
    ≈⟨ +-identityʳ _ ⟩
  f (inj₁ a)  ∎
∑-δˡ (S ⊕ T) (inj₂ b) f = begin
  ∑ S (λ s → 0# * f (inj₁ s)) + ∑ T (λ t → δ T b t * f (inj₂ t))
    ≈⟨ +-cong (∑-zero S (λ s → zeroˡ _)) (∑-δˡ T b (f ∘ inj₂)) ⟩
  0# + f (inj₂ b)
    ≈⟨ +-identityˡ _ ⟩
  f (inj₂ b)  ∎

-- Sifting, delta on the right of the summand.

∑ᶠ-δʳ : ∀ n (a : Fin n) (f : Fin n → Carrier) → ∑ᶠ n (λ i → f i * δᶠ i a) ≈ f a
∑ᶠ-δʳ (suc n) zero f = begin
  f zero * 1# + ∑ᶠ n (λ i → f (suc i) * 0#)
    ≈⟨ +-cong (*-identityʳ _) (∑ᶠ-cong n (λ i → zeroʳ _)) ⟩
  f zero + ∑ᶠ n (λ _ → 0#)
    ≈⟨ +-congˡ (∑ᶠ-0 n) ⟩
  f zero + 0#
    ≈⟨ +-identityʳ _ ⟩
  f zero  ∎
∑ᶠ-δʳ (suc n) (suc a) f =
  trans (+-cong (zeroʳ _) (∑ᶠ-δʳ n a (f ∘ suc))) (+-identityˡ _)

∑-δʳ : ∀ S (a : Pos S) (f : Pos S → Carrier) → ∑ S (λ p → f p * δ S p a) ≈ f a
∑-δʳ 𝟏 a f = *-identityʳ _
∑-δʳ (ι n) a f = ∑ᶠ-δʳ n a f
∑-δʳ (S ⊗ T) (a , b) f = begin
  ∑ S (λ s → ∑ T (λ t → f (s , t) * (δ S s a * δ T t b)))
    ≈⟨ ∑-cong S (λ s → ∑-cong T (λ t → sym (*-assoc _ _ _))) ⟩
  ∑ S (λ s → ∑ T (λ t → (f (s , t) * δ S s a) * δ T t b))
    ≈⟨ ∑-cong S (λ s → ∑-δʳ T b (λ t → f (s , t) * δ S s a)) ⟩
  ∑ S (λ s → f (s , b) * δ S s a)
    ≈⟨ ∑-δʳ S a (λ s → f (s , b)) ⟩
  f (a , b)  ∎
∑-δʳ (S ⊕ T) (inj₁ a) f = begin
  ∑ S (λ s → f (inj₁ s) * δ S s a) + ∑ T (λ t → f (inj₂ t) * 0#)
    ≈⟨ +-cong (∑-δʳ S a (f ∘ inj₁)) (∑-zero T (λ t → zeroʳ _)) ⟩
  f (inj₁ a) + 0#
    ≈⟨ +-identityʳ _ ⟩
  f (inj₁ a)  ∎
∑-δʳ (S ⊕ T) (inj₂ b) f = begin
  ∑ S (λ s → f (inj₁ s) * 0#) + ∑ T (λ t → f (inj₂ t) * δ T t b)
    ≈⟨ +-cong (∑-zero S (λ s → zeroʳ _)) (∑-δʳ T b (f ∘ inj₂)) ⟩
  0# + f (inj₂ b)
    ≈⟨ +-identityˡ _ ⟩
  f (inj₂ b)  ∎
