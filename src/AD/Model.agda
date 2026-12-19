{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The semantic specification of AD, without any proof: for a set-valued
-- semantics of a signature and a semiring K with an inner product on each
-- base type,
--
--   dot A    the inner product on ⟦ A ⟧ₒ (0 on 𝟙, sums on products),
--   T f x v  the forward derivative (pushforward) of f at x along v:
--            the chain rule for ∘, componentwise for pairs and
--            projections, each generator's derivative Tᴳ,
--   Def f x  f is defined at x: every generator met while evaluating f
--            at x is at a point of its domain (Defᴳ).
--
-- Both reverse modes are specified against these (AD.Reverse.Correct:
-- `⟨ R f (x , b) , v ⟩ ≈ ⟨ b , T f x v ⟩`; AD.Full.Lin.Cotangent).  They
-- used to be defined in AD.Reverse.Correct, next to the proof for the
-- hand-written reverse mode Rᵒ; this module is what is left when that
-- proof is retired (ADPlan.md, 3b.5).
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Ty
open import Algebra.Bundles using (Semiring)
open import Level using (Level; _⊔_; suc)

module AD.Model {Σ : Sig} {c k ℓk} (K : Semiring k ℓk)
  (⟦_⟧ᵀ : Ty → Set c)
  where

open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Category.Monoidal.Instance.Sets using (module Product)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Unit.Polymorphic.Base using (⊤; tt)

open import Syntax.Free Σ hiding (Δ; _≈_)

SetsCC : CartesianCategory (suc c) c c
SetsCC = record { U = Sets c ; cartesian = Product.Sets-is }

open import Syntax.Free.Universal Σ SetsCC ⟦_⟧ᵀ using (⟦_⟧ₒ; Gens; module Interpret)

open Semiring K renaming (Carrier to Kc) hiding (zero)

private
  variable
    A B : Obj

module Model (⟦_⟧ᴳ : Gens) {d : Level}
  (dotᵗ : ∀ t → ⟦ t ⟧ᵀ → ⟦ t ⟧ᵀ → Kc)
  (Tᴳ   : ∀ {A B} → Σ A B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ)
  (Defᴳ : ∀ {A B} → Σ A B → ⟦ A ⟧ₒ → Set d)
  where

  open Interpret ⟦_⟧ᴳ using (⟦_⟧)

  dot : ∀ A → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → Kc
  dot 𝟙       _       _         = 0#
  dot (‵ t)   x       y         = dotᵗ t x y
  dot (A × B) (x , y) (x′ , y′) = dot A x x′ + dot B y y′

  T : A ⇒ B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
  T id        x v = v
  T (g ∘ f)   x v = T g (⟦ f ⟧ x) (T f x v)
  T (gen σ)   x v = Tᴳ σ x v
  T !         x v = tt
  T π₁        x v = proj₁ v
  T π₂        x v = proj₂ v
  T ⟨ f , g ⟩ x v = T f x v , T g x v

  Def : A ⇒ B → ⟦ A ⟧ₒ → Set d
  Def (g ∘ f)   x = Def f x ∧ Def g (⟦ f ⟧ x)
  Def (gen σ)   x = Defᴳ σ x
  Def ⟨ f , g ⟩ x = Def f x ∧ Def g x
  Def _         x = ⊤
