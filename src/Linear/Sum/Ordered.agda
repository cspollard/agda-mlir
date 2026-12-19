{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Finite sums and Kronecker deltas over an ordered Heyting field.
--
--   ∑-pos : all terms ≥ 0 and one > 0  ⇒  the sum is > 0
--   δ-view : δ a b ≈ 0 or a ≡ b;  δ a a ≈ 1
--
-- So a sum over a fibre that contains a positive term is apart from
-- zero, which is what division by it needs.
------------------------------------------------------------------------

open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)

module Linear.Sum.Ordered {c ℓ₁ ℓ₂ ℓ₃} (F : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; map₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open OrderedHeytingField F hiding (zero)
open import Upstream.Field.Properties isOrderedHeytingField using (0<+0≤)
open import Linear.Shape
open import Linear.Sum.Base rawSemiring using (∑; ∑ᶠ; δ; δᶠ)

------------------------------------------------------------------------
-- Deltas

δᶠ-view : ∀ {n} (i j : Fin n) → δᶠ i j ≈ 0# ⊎ i ≡ j
δᶠ-view zero    zero    = inj₂ ≡.refl
δᶠ-view zero    (suc j) = inj₁ refl
δᶠ-view (suc i) zero    = inj₁ refl
δᶠ-view (suc i) (suc j) = map₂ (≡.cong suc) (δᶠ-view i j)

private
  ⊗-view : ∀ {A B : Set} {a c : A} {b d : B} {x y : Carrier} →
           x ≈ 0# ⊎ a ≡ c → y ≈ 0# ⊎ b ≡ d → x * y ≈ 0# ⊎ (a , b) ≡ (c , d)
  ⊗-view (inj₁ e)      _             = inj₁ (trans (*-congʳ e) (zeroˡ _))
  ⊗-view (inj₂ ≡.refl) (inj₁ e)      = inj₁ (trans (*-congˡ e) (zeroʳ _))
  ⊗-view (inj₂ ≡.refl) (inj₂ ≡.refl) = inj₂ ≡.refl

δ-view : ∀ S (a b : Pos S) → δ S a b ≈ 0# ⊎ a ≡ b
δ-view 𝟏       tt       tt       = inj₂ ≡.refl
δ-view (ι n)   i        j        = δᶠ-view i j
δ-view (S ⊗ T) (a , b)  (c , d)  = ⊗-view (δ-view S a c) (δ-view T b d)
δ-view (S ⊕ T) (inj₁ a) (inj₁ c) = map₂ (≡.cong inj₁) (δ-view S a c)
δ-view (S ⊕ T) (inj₁ a) (inj₂ d) = inj₁ refl
δ-view (S ⊕ T) (inj₂ b) (inj₁ c) = inj₁ refl
δ-view (S ⊕ T) (inj₂ b) (inj₂ d) = map₂ (≡.cong inj₂) (δ-view T b d)

δᶠ-refl : ∀ {n} (i : Fin n) → δᶠ i i ≈ 1#
δᶠ-refl zero    = refl
δᶠ-refl (suc i) = δᶠ-refl i

δ-refl : ∀ S (a : Pos S) → δ S a a ≈ 1#
δ-refl 𝟏       tt       = refl
δ-refl (ι n)   i        = δᶠ-refl i
δ-refl (S ⊗ T) (a , b)  = trans (*-cong (δ-refl S a) (δ-refl T b)) (*-identityˡ 1#)
δ-refl (S ⊕ T) (inj₁ a) = δ-refl S a
δ-refl (S ⊕ T) (inj₂ b) = δ-refl T b

δ-≡ : ∀ S {a b : Pos S} → a ≡ b → δ S a b ≈ 1#
δ-≡ S {a} ≡.refl = δ-refl S a

------------------------------------------------------------------------
-- Positivity of sums

∑ᶠ-nonneg : ∀ n (f : Fin n → Carrier) → (∀ i → 0# ≤ f i) → 0# ≤ ∑ᶠ n f
∑ᶠ-nonneg zero    f h = ≤-refl
∑ᶠ-nonneg (suc n) f h = 0≤+0≤ (h zero) (∑ᶠ-nonneg n (f ∘ suc) (h ∘ suc))

∑-nonneg : ∀ S (f : Pos S → Carrier) → (∀ p → 0# ≤ f p) → 0# ≤ ∑ S f
∑-nonneg 𝟘       f h = ≤-refl
∑-nonneg 𝟏       f h = h tt
∑-nonneg (ι n)   f h = ∑ᶠ-nonneg n f h
∑-nonneg (S ⊗ T) f h = ∑-nonneg S _ (λ s → ∑-nonneg T _ (λ t → h (s , t)))
∑-nonneg (S ⊕ T) f h = 0≤+0≤ (∑-nonneg S _ (h ∘ inj₁)) (∑-nonneg T _ (h ∘ inj₂))

∑ᶠ-pos : ∀ n (f : Fin n → Carrier) → (∀ i → 0# ≤ f i) → ∀ i₀ → 0# < f i₀ → 0# < ∑ᶠ n f
∑ᶠ-pos (suc n) f h zero    p = 0<+0≤ p (∑ᶠ-nonneg n (f ∘ suc) (h ∘ suc))
∑ᶠ-pos (suc n) f h (suc i) p = 0≤+0< (h zero) (∑ᶠ-pos n (f ∘ suc) (h ∘ suc) i p)

∑-pos : ∀ S (f : Pos S → Carrier) → (∀ p → 0# ≤ f p) → ∀ p₀ → 0# < f p₀ → 0# < ∑ S f
∑-pos 𝟏       f h tt         p = p
∑-pos (ι n)   f h i          p = ∑ᶠ-pos n f h i p
∑-pos (S ⊗ T) f h (s₀ , t₀)  p =
  ∑-pos S _ (λ s → ∑-nonneg T _ (λ t → h (s , t))) s₀ (∑-pos T _ (λ t → h (s₀ , t)) t₀ p)
∑-pos (S ⊕ T) f h (inj₁ a)   p = 0<+0≤ (∑-pos S _ (h ∘ inj₁) a p) (∑-nonneg T _ (h ∘ inj₂))
∑-pos (S ⊕ T) f h (inj₂ b)   p = 0≤+0< (∑-nonneg S _ (h ∘ inj₁)) (∑-pos T _ (h ∘ inj₂) b p)
