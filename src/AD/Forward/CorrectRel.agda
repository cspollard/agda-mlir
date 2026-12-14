{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- D computes the forward derivative up to a logical relation
-- (Syntax.Free.Relation): AD.Forward.Correct for a source signature Σ
-- and a target signature Σ′, with equality replaced by Eq for a base
-- relation (for tensors, entry-by-entry equality, which holds where ≡
-- needs function extensionality).
--
-- If each generator's derivative term is Eq-related to (⟦ σ ⟧ x , Tᴳ σ x v)
-- on the bundle, then for every f
--
--   ⟦ D f ⟧′ (zip x v)  ≋⟨ Bun B ⟩  zip (⟦ f ⟧ x) (T f x v).
--
-- Only composition needs the congruence of Σ′ morphisms (resp, from the
-- generators respecting Eq); the other cases are by definition.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Ty
open import Relation.Binary.Structures using (IsEquivalence)

module AD.Forward.CorrectRel {Σ Σ′ : Sig} {c ℓ} (V′ : Ty → Set c)
  (Rᵗ : ∀ t → V′ t → V′ t → Set ℓ) (isEq : ∀ t → IsEquivalence (Rᵗ t)) where

open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Category.Monoidal.Instance.Sets using (module Product)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
import Level

import Syntax.Free Σ as F
import AD.Forward Σ Σ′ as Fwd
open Fwd using (Bun; module Derivative)
import Syntax.Free.Relation Σ′ V′ as Rel

SetsCC : CartesianCategory (Level.suc c) c c
SetsCC = record { U = Sets c ; cartesian = Product.Sets-is }

import Syntax.Free.Universal Σ SetsCC V′ as Ev
import Syntax.Free.Universal Σ′ SetsCC V′ as Ev′
open Ev using (⟦_⟧ₒ)

private
  variable
    A B : Obj

module Model (⟦_⟧ᴳ : Ev.Gens) (⟦_⟧′ᴳ : Ev′.Gens)
             (respᴳ : ∀ {A B} (g : Σ′ A B) {x y} → Rel.Equality.Eq Rᵗ isEq A x y →
                      Rel.Equality.Eq Rᵗ isEq B (⟦ g ⟧′ᴳ x) (⟦ g ⟧′ᴳ y))
             (Tᴳ : ∀ {A B} → Σ A B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ)
             (Dᴳ : Fwd.Gens) where

  open Ev.Interpret ⟦_⟧ᴳ public using (⟦_⟧)
  open Ev′.Interpret ⟦_⟧′ᴳ public renaming (⟦_⟧ to ⟦_⟧′)
  open Rel.Resp Rᵗ isEq ⟦_⟧′ᴳ respᴳ public using (resp; Eq; ≋-refl; ≋-sym; ≋-trans)
  open Derivative Dᴳ using (D)

  T : A F.⇒ B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
  T F.id        x v = v
  T (g F.∘ f)   x v = T g (⟦ f ⟧ x) (T f x v)
  T (F.gen σ)   x v = Tᴳ σ x v
  T F.!         x v = tt
  T F.π₁        x v = proj₁ v
  T F.π₂        x v = proj₂ v
  T F.⟨ f , g ⟩ x v = T f x v , T g x v

  zip : ∀ A → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ Bun A ⟧ₒ
  zip 𝟙       x v = tt
  zip (‵ t)   x v = x , v
  zip (A × B) x v = zip A (proj₁ x) (proj₁ v) , zip B (proj₂ x) (proj₂ v)

  module Proof (Dᴳ-ok : ∀ {A B} (σ : Σ A B) x v →
                        Eq (Bun B) (⟦ Dᴳ σ ⟧′ (zip A x v)) (zip B (⟦ σ ⟧ᴳ x) (Tᴳ σ x v))) where

    D-correct : ∀ (f : A F.⇒ B) x v →
                Eq (Bun B) (⟦ D f ⟧′ (zip A x v)) (zip B (⟦ f ⟧ x) (T f x v))
    D-correct {A} F.id    x v = ≋-refl (Bun A) _
    D-correct {A} {B} (g F.∘ f) x v =
      ≋-trans (Bun B) (resp (D g) (D-correct f x v)) (D-correct g (⟦ f ⟧ x) (T f x v))
    D-correct (F.gen σ)   x v = Dᴳ-ok σ x v
    D-correct F.!         x v = tt
    D-correct {A × B} F.π₁ x v = ≋-refl (Bun A) _
    D-correct {A × B} F.π₂ x v = ≋-refl (Bun B) _
    D-correct F.⟨ f , g ⟩ x v = D-correct f x v , D-correct g x v
