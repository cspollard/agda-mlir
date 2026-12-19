{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Semantics commutes with the embedding of Syntax.Lin.Subst: if the
-- expansion of each primal generator of Σ₁ reads as the generator, and
-- each injected linear generator reads as the original, then
--
--   ⟦ embL t ⟧ˡ x v  ≡  ⟦ t ⟧ˡ x v
--
-- (and the primal part: ⟦ ⟪ h ⟫ f ⟧ x ≡ ⟦ f ⟧ x).  So the adjoint law of
-- an embedded generator is the one of the original (Stage 3b.1).
------------------------------------------------------------------------

open import Algebra.Bundles using (CommutativeMonoid)
open import Level using (Level)
open import Syntax.Sig using (Sig)
open import Syntax.Ty using (Ty; Obj)
open import Syntax.Lin.Obj
open import Syntax.Lin.Space using (Space; module Vec)
import Syntax.Free as Fr

module Syntax.Lin.SubstSem {c ℓ} (Σ₁ Σ₂ : Sig)
  (Λ₁ Λ₂ : Obj → LObj Ty → LObj Ty → Set)
  (h : ∀ {A B} → Σ₁ A B → Fr._⇒_ Σ₂ A B)
  (k : ∀ {P X Y} → Λ₁ P X Y → Λ₂ P X Y)
  (K : CommutativeMonoid c ℓ) (S : Space K Ty) (V′ : Ty → Set c) where

open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym; subst)
open import Data.Unit.Polymorphic.Base using (tt)

import Syntax.Free Σ₁ as F₁
import Syntax.Free Σ₂ as F₂
open import Syntax.Free.Subst Σ₁ Σ₂ using (⟪_⟫)
open import Syntax.Lin.Subst Σ₁ Σ₂ Λ₁ Λ₂ h k using (embL)

private
  L₁ L₂ : LinSig
  L₁ = record { Base = Ty ; Λ = Λ₁ }
  L₂ = record { Base = Ty ; Λ = Λ₂ }

import Syntax.Lin.Core Σ₁ L₁ as C₁′
import Syntax.Lin.Core Σ₂ L₂ as C₂′
import Syntax.Lin.Model Σ₁ L₁ K S V′ as M₁
import Syntax.Lin.Model Σ₂ L₂ K S V′ as M₂
open Vec K Ty S using (Vec; plusV)
import Syntax.Free.Universal Σ₁ M₁.SetsCC V′ as Ev₁
import Syntax.Free.Universal Σ₂ M₂.SetsCC V′ as Ev₂

module _ {d : Level}
  (⟦_⟧ᴳ₁ : Ev₁.Gens) (⟦_⟧ᴸ₁ : ∀ {P X Y} → Λ₁ P X Y → Ev₁.⟦ P ⟧ₒ → Vec X → Vec Y)
  (Def₁ : ∀ {P X Y} → Λ₁ P X Y → Ev₁.⟦ P ⟧ₒ → Set d)
  (⟦_⟧ᴳ₂ : Ev₂.Gens) (⟦_⟧ᴸ₂ : ∀ {P X Y} → Λ₂ P X Y → Ev₂.⟦ P ⟧ₒ → Vec X → Vec Y)
  (Def₂ : ∀ {P X Y} → Λ₂ P X Y → Ev₂.⟦ P ⟧ₒ → Set d)
  (agG : ∀ {A B} (σ : Σ₁ A B) x → Ev₂.Interpret.⟦_⟧ ⟦_⟧ᴳ₂ (h σ) x ≡ ⟦ σ ⟧ᴳ₁ x)
  (agL : ∀ {P X Y} (l : Λ₁ P X Y) q v → ⟦ k l ⟧ᴸ₂ q v ≡ ⟦ l ⟧ᴸ₁ q v) where

  module S₁ = M₁.Semantics ⟦_⟧ᴳ₁ ⟦_⟧ᴸ₁ Def₁
  module S₂ = M₂.Semantics ⟦_⟧ᴳ₂ ⟦_⟧ᴸ₂ Def₂
  open Ev₁.Interpret ⟦_⟧ᴳ₁ using () renaming (⟦_⟧ to ⟦_⟧₁)
  open Ev₂.Interpret ⟦_⟧ᴳ₂ using () renaming (⟦_⟧ to ⟦_⟧₂)

  primal-sem : ∀ {A B} (f : A F₁.⇒ B) x → ⟦ ⟪ h ⟫ f ⟧₂ x ≡ ⟦ f ⟧₁ x
  primal-sem F₁.id        x = refl
  primal-sem (g F₁.∘ f)   x = trans (cong ⟦ ⟪ h ⟫ g ⟧₂ (primal-sem f x)) (primal-sem g (⟦ f ⟧₁ x))
  primal-sem (F₁.gen σ)   x = agG σ x
  primal-sem F₁.!         x = refl
  primal-sem F₁.π₁        x = refl
  primal-sem F₁.π₂        x = refl
  primal-sem F₁.⟨ f , g ⟩ x = cong₂ _,_ (primal-sem f x) (primal-sem g x)

  embL-sem : ∀ {Γ X Y} (t : C₁′.Lin Γ X Y) x v → S₂.⟦ embL t ⟧ˡ x v ≡ S₁.⟦ t ⟧ˡ x v
  embL-sem C₁′.idˡ         x v = refl
  embL-sem (g C₁′.∘ˡ f)    x v = trans (cong (S₂.⟦ embL g ⟧ˡ x) (embL-sem f x v)) (embL-sem g x _)
  embL-sem C₁′.0ˡ          x v = refl
  embL-sem {Y = Y} (f C₁′.+ˡ g) x v = cong₂ (plusV Y) (embL-sem f x v) (embL-sem g x v)
  embL-sem C₁′.π₁ˡ         x v = refl
  embL-sem C₁′.π₂ˡ         x v = refl
  embL-sem C₁′.⟨ f , g ⟩ˡ  x v = cong₂ _,_ (embL-sem f x v) (embL-sem g x v)
  embL-sem {Y = Y} C₁′.[ f , g ]ˡ x v =
    cong₂ (plusV Y) (embL-sem f x (proj₁ v)) (embL-sem g x (proj₂ v))
  embL-sem (C₁′.lgen l p)  x v =
    trans (cong (λ q → ⟦ k l ⟧ᴸ₂ q v) (primal-sem p x)) (agL l _ v)

  -- Domains are carried along the embedding, given that each embedded
  -- generator's domain contains the original's.
  embL-Def : (agD : ∀ {P X Y} (l : Λ₁ P X Y) q → Def₁ l q → Def₂ (k l) q) →
             ∀ {Γ X Y} (t : C₁′.Lin Γ X Y) x → S₁.DefL t x → S₂.DefL (embL t) x
  embL-Def agD C₁′.idˡ         x d       = tt
  embL-Def agD (g C₁′.∘ˡ f)    x (a , b) = embL-Def agD f x a , embL-Def agD g x b
  embL-Def agD C₁′.0ˡ          x d       = tt
  embL-Def agD (f C₁′.+ˡ g)    x (a , b) = embL-Def agD f x a , embL-Def agD g x b
  embL-Def agD C₁′.π₁ˡ         x d       = tt
  embL-Def agD C₁′.π₂ˡ         x d       = tt
  embL-Def agD C₁′.⟨ f , g ⟩ˡ  x (a , b) = embL-Def agD f x a , embL-Def agD g x b
  embL-Def agD C₁′.[ f , g ]ˡ  x (a , b) = embL-Def agD f x a , embL-Def agD g x b
  embL-Def agD (C₁′.lgen l p)  x d       = subst (Def₂ (k l)) (sym (primal-sem p x)) (agD l _ d)
