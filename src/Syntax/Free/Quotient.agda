{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The equality of the free cartesian category over a signature Σ,
-- quotiented by a theory Th.
--
-- _≈_ is the least congruence making the syntax (Syntax.Free.Core) a
-- cartesian category and containing the equations of Th (`axiom`).
-- The constructors are deliberately named after (and shaped like) the
-- fields of agda-categories' Category, Terminal and Product records,
-- so the instances in Syntax.Free.Category are direct.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
import Syntax.Free.Core as Core

module Syntax.Free.Quotient (Σ : Sig) (Th : Core.Theory Σ) where

open import Syntax.Ty
open import Syntax.Free.Core Σ

private
  variable
    A B C D : Obj
    f g h i : A ⇒ B

infix 4 _≈_

data _≈_ : (f g : A ⇒ B) → Set where
  -- the theory
  axiom     : Th f g → f ≈ g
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
  unique    : {h : C ⇒ A × B} {f : C ⇒ A} {g : C ⇒ B} →
              π₁ ∘ h ≈ f → π₂ ∘ h ≈ g → ⟨ f , g ⟩ ≈ h
