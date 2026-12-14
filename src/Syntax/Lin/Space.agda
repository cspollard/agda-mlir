{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Vector spaces for the semantic model of the linear fibre language:
-- a carrier for each base linear type with a zero, a sum, and a
-- bilinear pairing into a commutative monoid K, lifted to all linear
-- objects (𝟘 ↦ ⊤, ⊕ ↦ ×, pairing of a ⊕ is the sum of the pairings).
--
-- Only the laws the transpose theorem uses are asked for: the pairing
-- is additive in each argument (and so sends 0 to ε).
------------------------------------------------------------------------

open import Algebra.Bundles using (CommutativeMonoid)

module Syntax.Lin.Space {c ℓ} (K : CommutativeMonoid c ℓ) (Base : Set) where

open import Level using (suc; _⊔_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Algebra.Properties.CommutativeSemigroup
  (CommutativeMonoid.commutativeSemigroup K) using (interchange)
open import Syntax.Lin.Obj

open CommutativeMonoid K
  renaming (Carrier to Kᶜ; _∙_ to _⊞_; ε to 0ᴷ)

record Space : Set (suc c ⊔ ℓ) where
  field
    Car    : Base → Set c
    zeroᵇ  : ∀ b → Car b
    plusᵇ  : ∀ b → Car b → Car b → Car b
    dotᵇ   : ∀ b → Car b → Car b → Kᶜ
    dot-0ˡ : ∀ b v → dotᵇ b (zeroᵇ b) v ≈ 0ᴷ
    dot-0ʳ : ∀ b v → dotᵇ b v (zeroᵇ b) ≈ 0ᴷ
    dot-+ˡ : ∀ b a a′ v → dotᵇ b (plusᵇ b a a′) v ≈ dotᵇ b a v ⊞ dotᵇ b a′ v
    dot-+ʳ : ∀ b v a a′ → dotᵇ b v (plusᵇ b a a′) ≈ dotᵇ b v a ⊞ dotᵇ b v a′

module Vec (S : Space) where
  open Space S

  Vec : LObj Base → Set c
  Vec 𝟘         = ⊤
  Vec ⌈ b ⌉     = Car b
  Vec (X ⊕ Y)   = Vec X × Vec Y

  zeroV : ∀ X → Vec X
  zeroV 𝟘         = tt
  zeroV ⌈ b ⌉     = zeroᵇ b
  zeroV (X ⊕ Y)   = zeroV X , zeroV Y

  plusV : ∀ X → Vec X → Vec X → Vec X
  plusV 𝟘         _ _ = tt
  plusV ⌈ b ⌉     a a′ = plusᵇ b a a′
  plusV (X ⊕ Y)   (a , b) (a′ , b′) = plusV X a a′ , plusV Y b b′

  dot : ∀ X → Vec X → Vec X → Kᶜ
  dot 𝟘         _ _ = 0ᴷ
  dot ⌈ b ⌉     a v = dotᵇ b a v
  dot (X ⊕ Y)   (a , b) (v , w) = dot X a v ⊞ dot Y b w

  dot-0ˡᵛ : ∀ X v → dot X (zeroV X) v ≈ 0ᴷ
  dot-0ˡᵛ 𝟘         v = refl
  dot-0ˡᵛ ⌈ b ⌉     v = dot-0ˡ b v
  dot-0ˡᵛ (X ⊕ Y)   (v , w) = trans (∙-cong (dot-0ˡᵛ X v) (dot-0ˡᵛ Y w)) (identityˡ 0ᴷ)

  dot-0ʳᵛ : ∀ X v → dot X v (zeroV X) ≈ 0ᴷ
  dot-0ʳᵛ 𝟘         v = refl
  dot-0ʳᵛ ⌈ b ⌉     v = dot-0ʳ b v
  dot-0ʳᵛ (X ⊕ Y)   (v , w) = trans (∙-cong (dot-0ʳᵛ X v) (dot-0ʳᵛ Y w)) (identityˡ 0ᴷ)

  dot-+ˡᵛ : ∀ X a a′ v → dot X (plusV X a a′) v ≈ dot X a v ⊞ dot X a′ v
  dot-+ˡᵛ 𝟘         a a′ v = sym (identityˡ 0ᴷ)
  dot-+ˡᵛ ⌈ b ⌉     a a′ v = dot-+ˡ b a a′ v
  dot-+ˡᵛ (X ⊕ Y)   (a₁ , a₂) (a₁′ , a₂′) (v , w) =
    trans (∙-cong (dot-+ˡᵛ X a₁ a₁′ v) (dot-+ˡᵛ Y a₂ a₂′ w))
          (interchange _ _ _ _)

  dot-+ʳᵛ : ∀ X v a a′ → dot X v (plusV X a a′) ≈ dot X v a ⊞ dot X v a′
  dot-+ʳᵛ 𝟘         v a a′ = sym (identityˡ 0ᴷ)
  dot-+ʳᵛ ⌈ b ⌉     v a a′ = dot-+ʳ b v a a′
  dot-+ʳᵛ (X ⊕ Y)   (v , w) (a₁ , a₂) (a₁′ , a₂′) =
    trans (∙-cong (dot-+ʳᵛ X v a₁ a₁′) (dot-+ʳᵛ Y w a₂ a₂′))
          (interchange _ _ _ _)
