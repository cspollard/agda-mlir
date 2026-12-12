{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Reverse-mode AD as a syntax transformation on the free cartesian
-- category (M6).
--
-- Following reverse derivative categories (Cockett, Cruttwell,
-- Gallagher, Lemay, MacAdam, Plotkin, Pronk, CSL 2020): every
-- f : A ⇒ B gets
--
--   R f : A × B ⇒ A      (a point, an output cotangent ↦ input cotangent)
--
-- by structural recursion, given the left-additive structure of the base
-- types (zero, plus) and each generator's reverse derivative:
--
--   R id        = π₂
--   R (g ∘ f)   = R f ∘ ⟨ π₁ , R g ∘ ⟨ f ∘ π₁ , π₂ ⟩ ⟩        (chain rule)
--   R ⟨ f , g ⟩ = R f ∘ (id × π₁)  +  R g ∘ (id × π₂)
--   R π₁        = ⟨ π₂ , 0 ⟩,  R π₂ = ⟨ 0 , π₂ ⟩,  R ! = 0
--
-- The result is syntax over the same signature, so it is emitted like
-- any program; the primal f ∘ π₁ repeated by the chain rule is shared
-- by the verified CSE (Codegen.CSE) when emitted.  A generator may have
-- no rule (nothing; e.g. a linalg read through a window), and then
-- neither has any morphism using it.
--
-- Cotangents live in the same types as values (tangent = value type);
-- for discrete types (integers, i1) every rule gives 0.  A base type
-- may lack zero or plus in the signature (a scalar body language has
-- no tensors): then R is nothing for morphisms that need them.
------------------------------------------------------------------------

open import Data.Maybe.Base using (Maybe)
open import Syntax.Sig using (Sig)
open import Syntax.Ty
import Syntax.Free as Fr

module AD.Reverse {Σ : Sig}
  (zeroᵗ : ∀ t → Maybe (Fr._⇒_ Σ 𝟙 (‵ t)))
  (plusᵗ : ∀ t → Maybe (Fr._⇒_ Σ (‵ t × ‵ t) (‵ t)))
  (Rᴳ : ∀ {A B} → Σ A B → Maybe (Fr._⇒_ Σ (A × B) A))
  where

open import Data.Maybe.Base using (just; nothing; _>>=_)
open import Syntax.Free Σ hiding (Δ)

private
  variable
    A B C : Obj

------------------------------------------------------------------------
-- Left-additive structure on every object

zero : ∀ A → Maybe (𝟙 ⇒ A)
zero 𝟙       = just !
zero (‵ t)   = zeroᵗ t
zero (A × B) = zero A >>= λ a → zero B >>= λ b → just ⟨ a , b ⟩

plus : ∀ A → Maybe (A × A ⇒ A)
plus 𝟙       = just !
plus (‵ t)   = plusᵗ t
plus (A × B) = plus A >>= λ p → plus B >>= λ q →
               just ⟨ p ∘ ⟨ π₁ ∘ π₁ , π₁ ∘ π₂ ⟩ , q ∘ ⟨ π₂ ∘ π₁ , π₂ ∘ π₂ ⟩ ⟩

-- 0 as a constant map.
0̂ : ∀ {X} A → Maybe (X ⇒ A)
0̂ A = zero A >>= λ z → just (z ∘ !)

------------------------------------------------------------------------
-- The reverse derivative

R : A ⇒ B → Maybe (A × B ⇒ A)
R id              = just π₂
R (_∘_ {B} g f)   = R f >>= λ Rf → R g >>= λ Rg →
                    just (Rf ∘ ⟨ π₁ , Rg ∘ ⟨ f ∘ π₁ , π₂ ⟩ ⟩)
R (gen σ)         = Rᴳ σ
R {A} !           = 0̂ A
R {A × B} π₁      = 0̂ B >>= λ z → just ⟨ π₂ , z ⟩
R {A × B} π₂      = 0̂ A >>= λ z → just ⟨ z , π₂ ⟩
R {C} ⟨ f , g ⟩   = R f >>= λ Rf → R g >>= λ Rg → plus C >>= λ p →
                    just (p ∘ ⟨ Rf ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩ , Rg ∘ ⟨ π₁ , π₂ ∘ π₂ ⟩ ⟩)

-- The gradient of a map: seed the output cotangent (1, for a scalar
-- or rank-0 loss).
grad : 𝟙 ⇒ B → A ⇒ B → Maybe (A ⇒ A)
grad one f = R f >>= λ Rf → just (Rf ∘ ⟨ id , one ∘ ! ⟩)
