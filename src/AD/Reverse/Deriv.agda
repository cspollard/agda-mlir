{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The forward derivative T of AD.Reverse.Correct is a derivative along
-- paths, for any signature whose generators are: the chain rule is
-- functoriality.
--
-- Fix a parameter set P (for the scalars: an interval of the reals) and,
-- on each base type t, a relation  Dᵗ t q q′  between paths
-- q q′ : P → ⟦ t ⟧ ("q′ is the derivative of q").  Extend it to every
-- object (trivial on 𝟙, componentwise on products), and define by
-- recursion on syntax the uniform domain condition
--
--   DI f q    every generator met while evaluating f along q satisfies
--             its condition DIᴳ along the path of its argument.
--
-- Theorem (deriv): if every generator maps a path with derivative q′
-- (within its condition) to a path with derivative t ↦ Tᴳ σ (q t) (q′ t),
-- then for every f : A ⇒ B,
--
--   D A q q′  →  DI f q  →  D B (λ t → ⟦ f ⟧ (q t)) (λ t → T f (q t) (q′ t)).
--
-- No case needs work beyond the generators': T was defined by the chain
-- rule, so composition, pairing and projections hold by definition.
-- And (domain): if each DIᴳ implies Defᴳ at every point of In, then
-- DI f q implies Def f (q t) at every such t, so that the transpose
-- theorems (correct, correctᵒ) apply along the path.
------------------------------------------------------------------------

open import Data.Bool.Base using (Bool)
open import Data.Maybe.Base using (Maybe)
open import Syntax.Sig using (Sig)
open import Syntax.Ty
import Syntax.Free as Fr
open import Algebra.Bundles using (Semiring)
open import Level using (Level)

module AD.Reverse.Deriv {Σ : Sig}
  (zeroᵗ : ∀ t → Maybe (Fr._⇒_ Σ 𝟙 (‵ t)))
  (plusᵗ : ∀ t → Maybe (Fr._⇒_ Σ (‵ t × ‵ t) (‵ t)))
  (Rᴳ : ∀ {A B} → Σ A B → Maybe (Fr._⇒_ Σ (A × B) A))
  (Zᴳ : ∀ {A B} → Σ A B → Bool)
  {c k ℓk} (K : Semiring k ℓk)
  (⟦_⟧ᵀ : Ty → Set c)
  where

open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Unit.Polymorphic.Base using (⊤; tt)

import AD.Reverse.Correct zeroᵗ plusᵗ Rᴳ Zᴳ K ⟦_⟧ᵀ as RC
open import Syntax.Free Σ hiding (Δ; _≈_)
open import Syntax.Free.Universal Σ RC.SetsCC ⟦_⟧ᵀ using (⟦_⟧ₒ; Gens; module Interpret)

private
  variable
    A B : Obj

module Model (⟦_⟧ᴳ : Gens) {d : Level}
  (dotᵗ : ∀ t → ⟦ t ⟧ᵀ → ⟦ t ⟧ᵀ → Semiring.Carrier K)
  (Tᴳ   : ∀ {A B} → Σ A B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ)
  (Defᴳ : ∀ {A B} → Σ A B → ⟦ A ⟧ₒ → Set d)
  where

  open RC.Model ⟦_⟧ᴳ dotᵗ Tᴳ Defᴳ using (T; Def)
  open Interpret ⟦_⟧ᴳ using (⟦_⟧)

  module Paths {p i e d′ : Level} (P : Set p) (In : P → Set i)
    (Dᵗ  : ∀ t → (P → ⟦ t ⟧ᵀ) → (P → ⟦ t ⟧ᵀ) → Set e)
    (DIᴳ : ∀ {A B} → Σ A B → (P → ⟦ A ⟧ₒ) → Set d′)
    where

    -- q′ is the derivative of the path q
    D : ∀ A → (P → ⟦ A ⟧ₒ) → (P → ⟦ A ⟧ₒ) → Set e
    D 𝟙       _ _  = ⊤
    D (‵ t)   q q′ = Dᵗ t q q′
    D (A × B) q q′ = D A (λ t → proj₁ (q t)) (λ t → proj₁ (q′ t))
                   ∧ D B (λ t → proj₂ (q t)) (λ t → proj₂ (q′ t))

    -- the uniform domain condition along q
    DI : A ⇒ B → (P → ⟦ A ⟧ₒ) → Set d′
    DI (g ∘ f)   q = DI f q ∧ DI g (λ t → ⟦ f ⟧ (q t))
    DI (gen σ)   q = DIᴳ σ q
    DI ⟨ f , g ⟩ q = DI f q ∧ DI g q
    DI _         q = ⊤

    -- what each generator must satisfy
    GD : Σ A B → Set _
    GD {A} {B} σ = ∀ q q′ → D A q q′ → DIᴳ σ q →
                   D B (λ t → ⟦ σ ⟧ᴳ (q t)) (λ t → Tᴳ σ (q t) (q′ t))

    module Proof (genD : ∀ {A B} (σ : Σ A B) → GD σ) where

      deriv : (f : A ⇒ B) → ∀ q q′ → D A q q′ → DI f q →
              D B (λ t → ⟦ f ⟧ (q t)) (λ t → T f (q t) (q′ t))
      deriv id        q q′ dq _          = dq
      deriv (g ∘ f)   q q′ dq (df , dg)  = deriv g _ _ (deriv f q q′ dq df) dg
      deriv (gen σ)   q q′ dq dσ         = genD σ q q′ dq dσ
      deriv !         q q′ dq _          = tt
      deriv π₁        q q′ dq _          = proj₁ dq
      deriv π₂        q q′ dq _          = proj₂ dq
      deriv ⟨ f , g ⟩ q q′ dq (df , dg)  = deriv f q q′ dq df , deriv g q q′ dq dg

    module Domain (defᴳ : ∀ {A B} (σ : Σ A B) q → DIᴳ σ q → ∀ t → In t → Defᴳ σ (q t)) where

      domain : (f : A ⇒ B) → ∀ q → DI f q → ∀ t → In t → Def f (q t)
      domain id        q _         t t∈ = tt
      domain (g ∘ f)   q (df , dg) t t∈ = domain f q df t t∈ , domain g _ dg t t∈
      domain (gen σ)   q dσ        t t∈ = defᴳ σ q dσ t t∈
      domain !         q _         t t∈ = tt
      domain π₁        q _         t t∈ = tt
      domain π₂        q _         t t∈ = tt
      domain ⟨ f , g ⟩ q (df , dg) t t∈ = domain f q df t t∈ , domain g q dg t t∈
