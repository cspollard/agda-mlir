{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Universal property of the free cartesian category.
--
-- Given a cartesian category 𝒟, an interpretation of base types and
-- an interpretation of each generator, there is a functor
--
--   ⟦_⟧F : Functor Free 𝒟
--
-- that is strictly cartesian (it sends 𝟙, _⊗_, !, π₁, π₂, ⟨_,_⟩ to
-- 𝒟's chosen structure on the nose), and it is cartesian in the sense
-- of agda-categories (IsCartesianF).  Any other assignment of
-- morphisms that preserves the structure up to ≈ and agrees on
-- generators is ≈ to it (uniqueness).
--
-- Every interpretation in this project (reference semantics, code
-- generation, AD, rewrites) is obtained from this module.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Syntax.Ty using (Ty; Obj; 𝟙; ‵_; _⊗_)

module Syntax.Free.Universal
  {o ℓ e} (Σ : Sig) (𝒟 : CartesianCategory o ℓ e) (⟦_⟧ᵀ : Ty → CartesianCategory.Obj 𝒟)
  where

open import Level using (_⊔_)
open import Categories.Functor.Core using (Functor)
open import Categories.Functor.Cartesian using (IsCartesianF; CartesianF)
open import Categories.Object.Product.Core (CartesianCategory.U 𝒟) using (Product⇒IsProduct)

import Syntax.Free Σ as F
open import Syntax.Free.Category Σ using (Free; FreeCC)

module 𝒟 = CartesianCategory 𝒟
open import Categories.Object.Terminal 𝒟.U using (Terminal)
open import Categories.Category.BinaryProducts 𝒟.U using (BinaryProducts)
module T = Terminal 𝒟.terminal
module P = BinaryProducts 𝒟.products
open 𝒟 using (_⇒_; _≈_; _∘_; id)
open T using (!)
open P using (π₁; π₂; ⟨_,_⟩)

private
  variable
    A B C : Obj

-- Objects: determined by the base types, products go to products.
⟦_⟧ₒ : Obj → 𝒟.Obj
⟦ 𝟙 ⟧ₒ     = T.⊤
⟦ ‵ t ⟧ₒ   = ⟦ t ⟧ᵀ
⟦ A ⊗ B ⟧ₒ = ⟦ A ⟧ₒ P.× ⟦ B ⟧ₒ

-- An interpretation of the generators of Σ.
Gens : Set ℓ
Gens = ∀ {A B} → Σ A B → ⟦ A ⟧ₒ ⇒ ⟦ B ⟧ₒ

module Interpret (⟦_⟧ᴳ : Gens) where

  -- Morphisms: the unique structure-preserving extension.
  ⟦_⟧ : A F.⇒ B → ⟦ A ⟧ₒ ⇒ ⟦ B ⟧ₒ
  ⟦ F.id ⟧        = id
  ⟦ f F.∘ g ⟧     = ⟦ f ⟧ ∘ ⟦ g ⟧
  ⟦ F.gen s ⟧     = ⟦ s ⟧ᴳ
  ⟦ F.! ⟧         = !
  ⟦ F.π₁ ⟧        = π₁
  ⟦ F.π₂ ⟧        = π₂
  ⟦ F.⟨ f , g ⟩ ⟧ = ⟨ ⟦ f ⟧ , ⟦ g ⟧ ⟩

  -- Soundness: equal syntax has equal meaning.
  ⟦⟧-resp-≈ : {f g : A F.⇒ B} → f F.≈ g → ⟦ f ⟧ ≈ ⟦ g ⟧
  ⟦⟧-resp-≈ F.≈-refl          = 𝒟.Equiv.refl
  ⟦⟧-resp-≈ (F.≈-sym p)       = 𝒟.Equiv.sym (⟦⟧-resp-≈ p)
  ⟦⟧-resp-≈ (F.≈-trans p q)   = 𝒟.Equiv.trans (⟦⟧-resp-≈ p) (⟦⟧-resp-≈ q)
  ⟦⟧-resp-≈ (F.∘-resp-≈ p q)  = 𝒟.∘-resp-≈ (⟦⟧-resp-≈ p) (⟦⟧-resp-≈ q)
  ⟦⟧-resp-≈ F.assoc           = 𝒟.assoc
  ⟦⟧-resp-≈ F.identityˡ       = 𝒟.identityˡ
  ⟦⟧-resp-≈ F.identityʳ       = 𝒟.identityʳ
  ⟦⟧-resp-≈ (F.!-unique f)    = T.!-unique ⟦ f ⟧
  ⟦⟧-resp-≈ F.project₁        = P.project₁
  ⟦⟧-resp-≈ F.project₂        = P.project₂
  ⟦⟧-resp-≈ (F.unique p q)    = P.unique (⟦⟧-resp-≈ p) (⟦⟧-resp-≈ q)

  -- Functoriality.
  ⟦_⟧F : Functor Free 𝒟.U
  ⟦_⟧F = record
    { F₀           = ⟦_⟧ₒ
    ; F₁           = ⟦_⟧
    ; identity     = 𝒟.Equiv.refl
    ; homomorphism = 𝒟.Equiv.refl
    ; F-resp-≈     = ⟦⟧-resp-≈
    }

  -- It is a cartesian functor: it preserves the terminal object and
  -- binary products (here: strictly).
  ⟦⟧-isCartesian : IsCartesianF FreeCC 𝒟 ⟦_⟧F
  ⟦⟧-isCartesian = record
    { F-resp-⊤ = T.⊤-is-terminal
    ; F-resp-× = Product⇒IsProduct P.product
    }

  ⟦_⟧CF : CartesianF FreeCC 𝒟
  ⟦_⟧CF = record { F = ⟦_⟧F ; isCartesian = ⟦⟧-isCartesian }

  -- Uniqueness: any assignment of morphisms (on the same objects) that
  -- preserves the cartesian structure and agrees with ⟦_⟧ᴳ on
  -- generators coincides with ⟦_⟧ up to ≈.  Note that G is not even
  -- assumed to respect ≈; that follows.
  record PreservesStructure (G : ∀ {A B} → A F.⇒ B → ⟦ A ⟧ₒ ⇒ ⟦ B ⟧ₒ) : Set e where
    field
      G-id  : ∀ {A} → G (F.id {A}) ≈ id
      G-∘   : ∀ {A B C} {f : B F.⇒ C} {g : A F.⇒ B} → G (f F.∘ g) ≈ G f ∘ G g
      G-gen : ∀ {A B} (s : Σ A B) → G (F.gen s) ≈ ⟦ s ⟧ᴳ
      G-π₁  : ∀ {A B} → G (F.π₁ {A} {B}) ≈ π₁
      G-π₂  : ∀ {A B} → G (F.π₂ {A} {B}) ≈ π₂
      G-⟨⟩  : ∀ {A B C} {f : C F.⇒ A} {g : C F.⇒ B} → G F.⟨ f , g ⟩ ≈ ⟨ G f , G g ⟩

  module _ {G : ∀ {A B} → A F.⇒ B → ⟦ A ⟧ₒ ⇒ ⟦ B ⟧ₒ} (P : PreservesStructure G) where
    open PreservesStructure P
    open 𝒟.HomReasoning

    ⟦⟧-unique : (f : A F.⇒ B) → G f ≈ ⟦ f ⟧
    ⟦⟧-unique F.id          = G-id
    ⟦⟧-unique (f F.∘ g)     = G-∘ ○ 𝒟.∘-resp-≈ (⟦⟧-unique f) (⟦⟧-unique g)
    ⟦⟧-unique (F.gen s)     = G-gen s
    ⟦⟧-unique F.!           = 𝒟.Equiv.sym (T.!-unique _)
    ⟦⟧-unique F.π₁          = G-π₁
    ⟦⟧-unique F.π₂          = G-π₂
    ⟦⟧-unique F.⟨ f , g ⟩   = G-⟨⟩ ○ P.⟨⟩-cong₂ (⟦⟧-unique f) (⟦⟧-unique g)
