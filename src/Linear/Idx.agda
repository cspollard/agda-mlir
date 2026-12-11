{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Idx: shapes and arbitrary maps of positions (semantic index maps).
-- Linear.Index gives the syntactic ones MLIR can express.
------------------------------------------------------------------------

module Linear.Idx where

open import Level using (0ℓ)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Categories.Category.Core using (Category)
open import Categories.Category.Helper using (categoryHelper)

open import Linear.Shape

------------------------------------------------------------------------
-- The category of position maps

infix 4 _⇒ᴵ_
_⇒ᴵ_ : Shape → Shape → Set
S ⇒ᴵ T = Pos S → Pos T

Idx : Category 0ℓ 0ℓ 0ℓ
Idx = categoryHelper record
  { Obj       = Shape
  ; _⇒_       = _⇒ᴵ_
  ; _≈_       = λ f g → ∀ x → f x ≡ g x
  ; id        = id
  ; _∘_       = λ g f → g ∘ f
  ; assoc     = λ x → ≡.refl
  ; identityˡ = λ x → ≡.refl
  ; identityʳ = λ x → ≡.refl
  ; equiv     = record
    { refl  = λ x → ≡.refl
    ; sym   = λ e x → ≡.sym (e x)
    ; trans = λ e₁ e₂ x → ≡.trans (e₁ x) (e₂ x)
    }
  ; ∘-resp-≈  = λ {_ _ _ f h g i} e₁ e₂ x → ≡.trans (≡.cong f (e₂ x)) (e₁ (i x))
  }

