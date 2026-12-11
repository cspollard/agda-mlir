{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Substitution of generators: functors between free categories.
--
-- A map σ sending each generator of Σ₁ to a *program* over Σ₂ extends
-- to a strict cartesian functor  ⟪_⟫ : Free Σ₁ → Free Σ₂.  Special
-- cases:
--
--   * renaming (σ s = gen (ρ s)), e.g. the injections into Σ₁ ⊕ Σ₂,
--     so programs over Arith can be reused in Arith ⊕ Raw;
--   * macro expansion / inlining (σ s = a definition of s).
--
-- Semantics commutes with substitution: interpreting ⟪ f ⟫ is
-- interpreting f with each generator read as its expansion
-- (⟦⟧-subst; a consequence of uniqueness).
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Syntax.Free.Subst (Σ₁ Σ₂ : Sig) where

open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Functor.Core using (Functor)
open import Categories.Functor.Cartesian using (IsCartesianF; CartesianF)

open import Syntax.Ty
import Syntax.Free Σ₁ as F₁
import Syntax.Free Σ₂ as F₂
open import Syntax.Free.Category Σ₁ using () renaming (Free to Free₁; FreeCC to FreeCC₁)
open import Syntax.Free.Category Σ₂ using () renaming (Free to Free₂; FreeCC to FreeCC₂; Free-cartesian to Free₂-cartesian)

private
  variable
    A B C : Obj

Subst : Set
Subst = ∀ {A B} → Σ₁ A B → A F₂.⇒ B

module _ (σ : Subst) where

  ⟪_⟫ : A F₁.⇒ B → A F₂.⇒ B
  ⟪ F₁.id ⟫        = F₂.id
  ⟪ f F₁.∘ g ⟫     = ⟪ f ⟫ F₂.∘ ⟪ g ⟫
  ⟪ F₁.gen s ⟫     = σ s
  ⟪ F₁.! ⟫         = F₂.!
  ⟪ F₁.π₁ ⟫        = F₂.π₁
  ⟪ F₁.π₂ ⟫        = F₂.π₂
  ⟪ F₁.⟨ f , g ⟩ ⟫ = F₂.⟨ ⟪ f ⟫ , ⟪ g ⟫ ⟩

  ⟪⟫-resp-≈ : {f g : A F₁.⇒ B} → f F₁.≈ g → ⟪ f ⟫ F₂.≈ ⟪ g ⟫
  ⟪⟫-resp-≈ F₁.≈-refl         = F₂.≈-refl
  ⟪⟫-resp-≈ (F₁.≈-sym p)      = F₂.≈-sym (⟪⟫-resp-≈ p)
  ⟪⟫-resp-≈ (F₁.≈-trans p q)  = F₂.≈-trans (⟪⟫-resp-≈ p) (⟪⟫-resp-≈ q)
  ⟪⟫-resp-≈ (F₁.∘-resp-≈ p q) = F₂.∘-resp-≈ (⟪⟫-resp-≈ p) (⟪⟫-resp-≈ q)
  ⟪⟫-resp-≈ F₁.assoc          = F₂.assoc
  ⟪⟫-resp-≈ F₁.identityˡ      = F₂.identityˡ
  ⟪⟫-resp-≈ F₁.identityʳ      = F₂.identityʳ
  ⟪⟫-resp-≈ (F₁.!-unique f)   = F₂.!-unique ⟪ f ⟫
  ⟪⟫-resp-≈ F₁.project₁       = F₂.project₁
  ⟪⟫-resp-≈ F₁.project₂       = F₂.project₂
  ⟪⟫-resp-≈ (F₁.unique p q)   = F₂.unique (⟪⟫-resp-≈ p) (⟪⟫-resp-≈ q)

  ⟪_⟫F : Functor Free₁ Free₂
  ⟪_⟫F = record
    { F₀           = λ A → A
    ; F₁           = ⟪_⟫
    ; identity     = F₂.≈-refl
    ; homomorphism = F₂.≈-refl
    ; F-resp-≈     = ⟪⟫-resp-≈
    }

  -- Strictly cartesian: 𝟙 and _⊗_ are sent to themselves.
  ⟪⟫-isCartesian : IsCartesianF FreeCC₁ FreeCC₂ ⟪_⟫F
  ⟪⟫-isCartesian = record
    { F-resp-⊤ = Terminal.⊤-is-terminal (Cartesian.terminal Free₂-cartesian)
    ; F-resp-× = Product⇒IsProduct (BinaryProducts.product (Cartesian.products Free₂-cartesian))
    }
    where
      open import Categories.Category.Cartesian Free₂ using (Cartesian)
      open import Categories.Object.Terminal Free₂ using (Terminal)
      open import Categories.Category.BinaryProducts Free₂ using (BinaryProducts)
      open import Categories.Object.Product.Core Free₂ using (Product⇒IsProduct)

  ⟪_⟫CF : CartesianF FreeCC₁ FreeCC₂
  ⟪_⟫CF = record { F = ⟪_⟫F ; isCartesian = ⟪⟫-isCartesian }

  --------------------------------------------------------------------
  -- Semantics commutes with substitution.

  module _ {o ℓ e} (𝒟 : CartesianCategory o ℓ e) (⟦_⟧ᵀ : _) where
    import Syntax.Free.Universal Σ₁ 𝒟 ⟦_⟧ᵀ as U₁
    import Syntax.Free.Universal Σ₂ 𝒟 ⟦_⟧ᵀ as U₂
    module 𝒟 = CartesianCategory 𝒟

    module _ (⟦_⟧ᴳ : U₂.Gens) where
      open U₂.Interpret ⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧₂)

      -- Σ₁'s generators, read through their expansions.
      expand : U₁.Gens
      expand s = ⟦ σ s ⟧₂

      open U₁.Interpret expand using (⟦⟧-unique; PreservesStructure) renaming (⟦_⟧ to ⟦_⟧₁)

      ⟦⟧-subst : (f : A F₁.⇒ B) → ⟦ ⟪ f ⟫ ⟧₂ 𝒟.≈ ⟦ f ⟧₁
      ⟦⟧-subst = ⟦⟧-unique {G = λ f → ⟦ ⟪ f ⟫ ⟧₂} record
        { G-id  = 𝒟.Equiv.refl
        ; G-∘   = 𝒟.Equiv.refl
        ; G-gen = λ _ → 𝒟.Equiv.refl
        ; G-π₁  = 𝒟.Equiv.refl
        ; G-π₂  = 𝒟.Equiv.refl
        ; G-⟨⟩  = 𝒟.Equiv.refl
        }

------------------------------------------------------------------------
-- Renaming

rename : (∀ {A B} → Σ₁ A B → Σ₂ A B) → A F₁.⇒ B → A F₂.⇒ B
rename ρ = ⟪_⟫ (λ s → F₂.gen (ρ s))
