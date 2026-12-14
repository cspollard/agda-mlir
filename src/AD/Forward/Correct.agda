{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The functor D of AD.Forward computes the forward derivative T of
-- AD.Reverse.Correct, over the Sets interpretation of the signature.
--
-- Fix a Sets interpretation of the base types (V′) and of the
-- generators, and for each generator a tangent map Tᴳ.  The semantic
-- forward derivative T is the one of AD.Reverse.Correct (chain rule by
-- recursion on syntax).  If each generator's derivative term Dᴳ σ
-- evaluates to (⟦ σ ⟧ x , Tᴳ σ x v) on the bundle (x, v), then so does
-- D f for every f:
--
--   ⟦ D f ⟧ (zip (x , v))  ≡  zip (⟦ f ⟧ x , T f x v).
--
-- zip puts a pair of an object's value and tangent in the shape of its
-- bundle.  This is the whole proof: the cases of D are those of the
-- universal property, so each is by definition, and only the
-- generators have content.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Ty

module AD.Forward.Correct {Σ : Sig} {c} (V′ : Ty → Set c) where

open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Category.Monoidal.Instance.Sets using (module Product)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; cong₂)
import Level

import Syntax.Free Σ as F
import AD.Forward Σ Σ as Fwd
open Fwd using (Bun; module Derivative)

SetsCC : CartesianCategory (Level.suc c) c c
SetsCC = record { U = Sets c ; cartesian = Product.Sets-is }

import Syntax.Free.Universal Σ SetsCC V′ as Ev
open Ev using (Gens; ⟦_⟧ₒ)

private
  variable
    A B : Obj

module Model (⟦_⟧ᴳ : Gens)
             (Tᴳ : ∀ {A B} → Σ A B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ)
             (Dᴳ : Fwd.Gens) where

  open Ev.Interpret ⟦_⟧ᴳ public using (⟦_⟧)
  open Derivative Dᴳ using (D)

  -- The forward derivative (as AD.Reverse.Correct.T).
  T : A F.⇒ B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
  T F.id        x v = v
  T (g F.∘ f)   x v = T g (⟦ f ⟧ x) (T f x v)
  T (F.gen σ)   x v = Tᴳ σ x v
  T F.!         x v = tt
  T F.π₁        x v = proj₁ v
  T F.π₂        x v = proj₂ v
  T F.⟨ f , g ⟩ x v = T f x v , T g x v

  -- A value and a tangent, in the shape of the bundle.
  zip : ∀ A → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ Bun A ⟧ₒ
  zip 𝟙       x v = tt
  zip (‵ t)   x v = x , v
  zip (A × B) x v = zip A (proj₁ x) (proj₁ v) , zip B (proj₂ x) (proj₂ v)

  module Proof (Dᴳ-ok : ∀ {A B} (σ : Σ A B) x v →
                    ⟦ Dᴳ σ ⟧ (zip A x v) ≡ zip B (⟦ σ ⟧ᴳ x) (Tᴳ σ x v)) where

    D-correct : ∀ (f : A F.⇒ B) x v → ⟦ D f ⟧ (zip A x v) ≡ zip B (⟦ f ⟧ x) (T f x v)
    D-correct F.id        x v = refl
    D-correct (g F.∘ f)   x v = trans (cong ⟦ D g ⟧ (D-correct f x v)) (D-correct g (⟦ f ⟧ x) (T f x v))
    D-correct (F.gen σ)   x v = Dᴳ-ok σ x v
    D-correct F.!         x v = refl
    D-correct F.π₁        x v = refl
    D-correct F.π₂        x v = refl
    D-correct F.⟨ f , g ⟩ x v = cong₂ _,_ (D-correct f x v) (D-correct g x v)
