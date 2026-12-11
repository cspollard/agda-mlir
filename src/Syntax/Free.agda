{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The free cartesian category over a signature Σ.
--
-- Morphisms are syntax; _≈_ is the least congruence making the syntax
-- a cartesian category.  The constructors of _≈_ are deliberately
-- named after (and shaped like) the fields of agda-categories'
-- Category, Terminal and Product records, so the instances in
-- Syntax.Free.Category are direct.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Syntax.Free (Σ : Sig) where

open import Syntax.Ty

private
  variable
    A B C D : Obj

infixr 9 _∘_
infix  4 _⇒_ _≈_

data _⇒_ : Obj → Obj → Set where
  id    : A ⇒ A
  _∘_   : B ⇒ C → A ⇒ B → A ⇒ C
  gen   : Σ A B → A ⇒ B
  !     : A ⇒ 𝟙
  π₁    : A ⊗ B ⇒ A
  π₂    : A ⊗ B ⇒ B
  ⟨_,_⟩ : C ⇒ A → C ⇒ B → C ⇒ A ⊗ B

private
  variable
    f g h i : A ⇒ B

data _≈_ : (f g : A ⇒ B) → Set where
  -- equivalence
  ≈-refl    : f ≈ f
  ≈-sym     : f ≈ g → g ≈ f
  ≈-trans   : f ≈ g → g ≈ h → f ≈ h
  -- category
  ∘-resp-≈  : {f h : B ⇒ C} {g i : A ⇒ B} → f ≈ h → g ≈ i → f ∘ g ≈ h ∘ i
  assoc     : {f : A ⇒ B} {g : B ⇒ C} {h : C ⇒ D} → (h ∘ g) ∘ f ≈ h ∘ (g ∘ f)
  identityˡ : id ∘ f ≈ f
  identityʳ : f ∘ id ≈ f
  -- terminal object
  !-unique  : (f : A ⇒ 𝟙) → ! ≈ f
  -- binary products
  project₁  : {f : C ⇒ A} {g : C ⇒ B} → π₁ ∘ ⟨ f , g ⟩ ≈ f
  project₂  : {f : C ⇒ A} {g : C ⇒ B} → π₂ ∘ ⟨ f , g ⟩ ≈ g
  unique    : {h : C ⇒ A ⊗ B} {f : C ⇒ A} {g : C ⇒ B} →
              π₁ ∘ h ≈ f → π₂ ∘ h ≈ g → ⟨ f , g ⟩ ≈ h

-- Derived combinators -------------------------------------------------

infixr 8 _⁂_
_⁂_ : A ⇒ B → C ⇒ D → A ⊗ C ⇒ B ⊗ D
f ⁂ g = ⟨ f ∘ π₁ , g ∘ π₂ ⟩

Δ : A ⇒ A ⊗ A
Δ = ⟨ id , id ⟩

swap : A ⊗ B ⇒ B ⊗ A
swap = ⟨ π₂ , π₁ ⟩
