{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A logical relation over the Sets interpretation of the free category.
--
-- Fix a Sets interpretation of the base types (V) and of the
-- generators.  Given an equivalence relation on each base type, the
-- relation Eq A on ⟦ A ⟧ₒ is defined by recursion on A (𝟙 trivial,
-- products componentwise).  It is a relation on the same carrier as
-- ⟦ A ⟧ₒ, not on the objects of a second model, so there is nothing to
-- cast.  Then, if every generator respects Eq,
--
--   resp     every morphism sends Eq-related inputs to Eq-related outputs;
--   resp-≈   so does equality in the quotient by a theory whose axioms
--            do (Over), relating the two sides:
--              f ≈ g,  Eq A x y  ⊢  Eq B (⟦ f ⟧ x) (⟦ g ⟧ y).
--
-- With the base relation ≡ on non-function types this is Interpret.Over
-- for Sets; with pointwise equality on tensors (function types, no
-- function extensionality under --safe) it is the equality in which
-- linalg's rewrites hold (Signature.Linalg.Pointwise).
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Ty

module Syntax.Free.Relation {c} (Σ : Sig) (V : Ty → Set c) where

open import Level using (suc)
open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Category.Monoidal.Instance.Sets using (module Product)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.Unit.Polymorphic.Base using (⊤)
open import Relation.Binary.Structures using (IsEquivalence)

import Syntax.Free Σ as F

private
  SetsCC : CartesianCategory (suc c) c c
  SetsCC = record { U = Sets c ; cartesian = Product.Sets-is }

open import Syntax.Free.Universal Σ SetsCC V using (⟦_⟧ₒ; Gens; module Interpret)

private
  variable
    A B : Obj

module Equality {ℓ} (Rᵗ : ∀ t → V t → V t → Set ℓ) (isEq : ∀ t → IsEquivalence (Rᵗ t)) where

  Eq : ∀ A → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → Set ℓ
  Eq 𝟙       _       _       = ⊤
  Eq (‵ t)   x       y       = Rᵗ t x y
  Eq (A × B) (a , b) (c , d) = Eq A a c ∧ Eq B b d

  syntax Eq A x y = x ≋⟨ A ⟩ y

  ≋-refl : ∀ A (x : ⟦ A ⟧ₒ) → x ≋⟨ A ⟩ x
  ≋-refl 𝟙       _       = _
  ≋-refl (‵ t)   x       = IsEquivalence.refl (isEq t)
  ≋-refl (A × B) (a , b) = ≋-refl A a , ≋-refl B b

  ≋-sym : ∀ A {x y : ⟦ A ⟧ₒ} → x ≋⟨ A ⟩ y → y ≋⟨ A ⟩ x
  ≋-sym 𝟙       _  = _
  ≋-sym (‵ t)   e  = IsEquivalence.sym (isEq t) e
  ≋-sym (A × B) {_ , _} {_ , _} (e₁ , e₂) = ≋-sym A e₁ , ≋-sym B e₂

  ≋-trans : ∀ A {x y z : ⟦ A ⟧ₒ} → x ≋⟨ A ⟩ y → y ≋⟨ A ⟩ z → x ≋⟨ A ⟩ z
  ≋-trans 𝟙       _  _  = _
  ≋-trans (‵ t)   e  e′ = IsEquivalence.trans (isEq t) e e′
  ≋-trans (A × B) {_ , _} {_ , _} {_ , _} (e₁ , e₂) (e₁′ , e₂′) = ≋-trans A e₁ e₁′ , ≋-trans B e₂ e₂′

module Resp {ℓ} (Rᵗ : ∀ t → V t → V t → Set ℓ) (isEq : ∀ t → IsEquivalence (Rᵗ t))
            (⟦_⟧ᴳ : Gens)
            (respᴳ : ∀ {A B} (g : Σ A B) {x y} → Equality.Eq Rᵗ isEq A x y →
                     Equality.Eq Rᵗ isEq B (⟦ g ⟧ᴳ x) (⟦ g ⟧ᴳ y)) where
  open Equality Rᵗ isEq public
  open Interpret ⟦_⟧ᴳ using (⟦_⟧)

  -- Every morphism respects Eq.
  resp : ∀ (f : A F.⇒ B) {x y} → x ≋⟨ A ⟩ y → ⟦ f ⟧ x ≋⟨ B ⟩ ⟦ f ⟧ y
  resp F.id          e = e
  resp (f F.∘ g)     e = resp f (resp g e)
  resp (F.gen g)     e = respᴳ g e
  resp F.!           e = _
  resp F.π₁ {_ , _} {_ , _} (e , _) = e
  resp F.π₂ {_ , _} {_ , _} (_ , e) = e
  resp F.⟨ f , g ⟩   e = resp f e , resp g e

  -- Equality in the quotient by a theory Th whose axioms respect Eq:
  -- equal morphisms send related inputs to related outputs.
  module Over (Th : F.Theory)
              (sound : ∀ {A B} {f g : A F.⇒ B} → Th f g →
                       ∀ {x y} → x ≋⟨ A ⟩ y → ⟦ f ⟧ x ≋⟨ B ⟩ ⟦ g ⟧ y) where
    import Syntax.Free.Quotient Σ Th as Q

    resp-≈ : ∀ {A B} {f g : A F.⇒ B} → f Q.≈ g →
             ∀ {x y} → x ≋⟨ A ⟩ y → ⟦ f ⟧ x ≋⟨ B ⟩ ⟦ g ⟧ y
    resp-≈ (Q.axiom a)                    e = sound a e
    resp-≈ (Q.≈-refl {f = f})             e = resp f e
    resp-≈ {A} {B} (Q.≈-sym p)            e = ≋-sym B (resp-≈ p (≋-sym A e))
    resp-≈ {A} {B} (Q.≈-trans p q) {_} {y} e = ≋-trans B (resp-≈ p e) (resp-≈ q (≋-refl A y))
    resp-≈ (Q.∘-resp-≈ p q)               e = resp-≈ p (resp-≈ q e)
    resp-≈ (Q.assoc {f = f} {g} {h})      e = resp (h F.∘ (g F.∘ f)) e
    resp-≈ (Q.identityˡ {f = f})          e = resp f e
    resp-≈ (Q.identityʳ {f = f})          e = resp f e
    resp-≈ (Q.!-unique f)                 e = _
    resp-≈ (Q.project₁ {f = f})           e = resp f e
    resp-≈ (Q.project₂ {g = g})           e = resp g e
    resp-≈ {A} {B × C} (Q.unique p q)     e =
      ≋-sym B (resp-≈ p (≋-sym A e)) , ≋-sym C (resp-≈ q (≋-sym A e))
