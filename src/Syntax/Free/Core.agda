{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The syntax of the free cartesian category over a signature Σ:
-- morphisms, and the combinators that need no equations.
--
-- The equality on morphisms is in Syntax.Free.Quotient, parameterised
-- by a theory (a family of extra equations between morphisms).  Every
-- theory shares these morphisms, so a program is typed once and a
-- larger theory only enlarges the equality.  Syntax.Free is this
-- syntax with the empty theory.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Syntax.Free.Core (Σ : Sig) where

open import Syntax.Ty

private
  variable
    A B C D : Obj

infixr 9 _∘_
infix  4 _⇒_

data _⇒_ : Obj → Obj → Set where
  id    : A ⇒ A
  _∘_   : B ⇒ C → A ⇒ B → A ⇒ C
  gen   : Σ A B → A ⇒ B
  !     : A ⇒ 𝟙
  π₁    : A × B ⇒ A
  π₂    : A × B ⇒ B
  ⟨_,_⟩ : C ⇒ A → C ⇒ B → C ⇒ A × B

-- A theory: extra equations between morphisms (see Syntax.Free.Quotient).
-- A family of equations, so side conditions can be indices of it.
Theory : Set₁
Theory = ∀ {A B} → A ⇒ B → A ⇒ B → Set

-- Derived combinators -------------------------------------------------

infixr 8 _⁂_
_⁂_ : A ⇒ B → C ⇒ D → A × C ⇒ B × D
f ⁂ g = ⟨ f ∘ π₁ , g ∘ π₂ ⟩

Δ : A ⇒ A × A
Δ = ⟨ id , id ⟩

swap : A × B ⇒ B × A
swap = ⟨ π₂ , π₁ ⟩
