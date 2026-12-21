{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The semantic forward derivative T of a program, and when it is
-- preserved by a theory (the equational theories' phase 6,
-- DesignRoadmap.md).
--
-- T is the chain rule by recursion on syntax (as AD.Model's), given a
-- tangent map Tᴳ for each generator.  Being defined on syntax, it is
-- not obviously a function of the morphism's class in a quotient.
-- Preserve shows that it is: for a theory Th whose axioms hold for the
-- values and for the tangents,
--
--   T-≈ :  f ≈ g,  x ≋ y,  v ≋ w   ⊢   T f x v ≋ T g y w.
--
-- The cartesian laws need nothing (they are the chain rule); only the
-- axioms have content.  So a program may be rewritten by any rule of
-- the theory (Syntax.Free.Rewrite) before it is differentiated.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Ty

module AD.Forward.Tangent {Σ : Sig} {c} (V′ : Ty → Set c) where

open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Category.Monoidal.Instance.Sets using (module Product)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.Structures using (IsEquivalence)
import Level

import Syntax.Free Σ as F
import Syntax.Free.Relation Σ V′ as Rel

private
  SetsCC : CartesianCategory (Level.suc c) c c
  SetsCC = record { U = Sets c ; cartesian = Product.Sets-is }

open import Syntax.Free.Universal Σ SetsCC V′ using (⟦_⟧ₒ; Gens; module Interpret)

private
  variable
    A B : Obj

module Model (⟦_⟧ᴳ : Gens)
             (Tᴳ : ∀ {A B} → Σ A B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ) where

  open Interpret ⟦_⟧ᴳ using (⟦_⟧)

  T : A F.⇒ B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
  T F.id        x v = v
  T (g F.∘ f)   x v = T g (⟦ f ⟧ x) (T f x v)
  T (F.gen σ)   x v = Tᴳ σ x v
  T F.!         x v = tt
  T F.π₁        x v = proj₁ v
  T F.π₂        x v = proj₂ v
  T F.⟨ f , g ⟩ x v = T f x v , T g x v

  module Preserve {ℓ} (Rᵗ : ∀ t → V′ t → V′ t → Set ℓ) (isEq : ∀ t → IsEquivalence (Rᵗ t))
      (respᴳ : ∀ {A B} (g : Σ A B) {x y} → Rel.Equality.Eq Rᵗ isEq A x y →
               Rel.Equality.Eq Rᵗ isEq B (⟦ g ⟧ᴳ x) (⟦ g ⟧ᴳ y))
      (Tᴳ-resp : ∀ {A B} (g : Σ A B) {x y v w} → Rel.Equality.Eq Rᵗ isEq A x y →
                 Rel.Equality.Eq Rᵗ isEq A v w → Rel.Equality.Eq Rᵗ isEq B (Tᴳ g x v) (Tᴳ g y w))
      (Th : F.Theory)
      (sound : ∀ {A B} {f g : A F.⇒ B} → Th f g → ∀ {x y} →
               Rel.Equality.Eq Rᵗ isEq A x y → Rel.Equality.Eq Rᵗ isEq B (⟦ f ⟧ x) (⟦ g ⟧ y))
      (T-sound : ∀ {A B} {f g : A F.⇒ B} → Th f g → ∀ x v →
                 Rel.Equality.Eq Rᵗ isEq B (T f x v) (T g x v))
    where

    open Rel.Resp Rᵗ isEq ⟦_⟧ᴳ respᴳ using (resp; Eq; ≋-refl; ≋-sym; ≋-trans; module Over)
    open Over Th sound using (resp-≈)
    import Syntax.Free.Quotient Σ Th as Q

    T-resp : ∀ (f : A F.⇒ B) {x y v w} → Eq A x y → Eq A v w → Eq B (T f x v) (T f y w)
    T-resp F.id        ex ev = ev
    T-resp (g F.∘ f)   ex ev = T-resp g (resp f ex) (T-resp f ex ev)
    T-resp (F.gen σ)   ex ev = Tᴳ-resp σ ex ev
    T-resp F.!         ex ev = _
    T-resp F.π₁ {v = _ , _} {_ , _} ex (e , _) = e
    T-resp F.π₂ {v = _ , _} {_ , _} ex (_ , e) = e
    T-resp F.⟨ f , g ⟩ ex ev = T-resp f ex ev , T-resp g ex ev

    T-≈ : ∀ {A B} {f g : A F.⇒ B} → f Q.≈ g →
          ∀ {x y v w} → Eq A x y → Eq A v w → Eq B (T f x v) (T g y w)
    T-≈ {A} {B} (Q.axiom {f = f} a) {y = y} {w = w} ex ev =
      ≋-trans B (T-resp f ex ev) (T-sound a y w)
    T-≈ (Q.≈-refl {f = f})             ex ev = T-resp f ex ev
    T-≈ {A} {B} (Q.≈-sym p)            ex ev = ≋-sym B (T-≈ p (≋-sym A ex) (≋-sym A ev))
    T-≈ {A} {B} (Q.≈-trans p q) {y = y} {w = w} ex ev =
      ≋-trans B (T-≈ p ex ev) (T-≈ q (≋-refl A y) (≋-refl A w))
    T-≈ (Q.∘-resp-≈ p q)               ex ev = T-≈ p (resp-≈ q ex) (T-≈ q ex ev)
    T-≈ (Q.assoc {f = f} {g} {h})      ex ev = T-resp (h F.∘ (g F.∘ f)) ex ev
    T-≈ (Q.identityˡ {f = f})          ex ev = T-resp f ex ev
    T-≈ (Q.identityʳ {f = f})          ex ev = T-resp f ex ev
    T-≈ (Q.!-unique f)                 ex ev = _
    T-≈ (Q.project₁ {f = f})           ex ev = T-resp f ex ev
    T-≈ (Q.project₂ {g = g})           ex ev = T-resp g ex ev
    T-≈ {A} {B × C} (Q.unique p q)     ex ev =
      ≋-sym B (T-≈ p (≋-sym A ex) (≋-sym A ev)) , ≋-sym C (T-≈ q (≋-sym A ex) (≋-sym A ev))
