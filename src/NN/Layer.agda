{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Layers as components: a forward pass that carries its parameters,
-- and how to initialise them from a key.
--
--   mlp = dense b n h ⊳ relu ▹ dense b h m
--
-- A Layer A B has a parameter object Par, a forward pass on terms
-- (Surface.Linalg), so composites inline into one program, and an
-- initialiser Key ⇒ Par (NN.Random).
--
--   l ▹ k   runs l then k; the parameters pair up (Par l × Par k), and
--           the key is split, l initialised from the first child and
--           k from the second (NN.Random.split).
--   l ⊳ f   runs l, then a function without parameters (relu, a pool).
--
-- model l : A × Par l ⇒ B is the closed program, a morphism of 𝓕 Linalg,
-- which grad differentiates in the parameters as before.
------------------------------------------------------------------------

module NN.Layer where


open import Data.Sum.Base using (inj₁)

open import Syntax.Ty using (Obj; _×_; Scalar)
open import Linear.Index using (Prod)
open import Signature.Arith using (const)
open import Signature.Real using (Body)
open import Signature.Linalg using (Linalg; Tsr; map; [])
import Syntax.Free Body as BF
import Syntax.Free Linalg as F
open import Surface.Linalg using (Tm; Cx; fun₂; fst; snd)
import NN.Random as R
import Syntax.Free R.LI as FR
open import Syntax.Free.Subst Linalg R.LI using (rename)

private
  variable
    A B C : Obj

record Layer (A B : Obj) : Set where
  field
    Par  : Obj
    fwd  : ∀ {Γ} → Tm Γ A → Tm Γ Par → Tm Γ B
    init : R.Key FR.⇒ Par
open Layer public

infixl 5 _▹_ _⊳_

_▹_ : Layer A B → Layer B C → Layer A C
l ▹ k = record
  { Par  = Par l × Par k
  ; fwd  = λ x p → fwd k (fwd l x (fst p)) (snd p)
  ; init = FR.⟨ init l FR.∘ FR.π₁ , init k FR.∘ FR.π₂ ⟩ FR.∘ R.split
  }

_⊳_ : Layer A B → (∀ {Γ : Cx} → Tm Γ B → Tm Γ C) → Layer A C
l ⊳ f = record { Par = Par l ; fwd = λ x p → f (fwd l x p) ; init = init l }

-- The closed program of a layer.
model : (l : Layer A B) → A × Par l F.⇒ B
model l = fun₂ λ x p → fwd l x p

-- A Linalg program as an initialiser's part.
linᴿ : ∀ {X Y} → X F.⇒ Y → X FR.⇒ Y
linᴿ = rename inj₁

-- Zeros (for biases), whatever the key.
zerosᴿ : ∀ s Z → R.Key FR.⇒ Tsr Z s
zerosᴿ s Z = linᴿ (F.gen (map s [] (BF.gen (inj₁ (const s 0))))) FR.∘ FR.!

onesᴿ : ∀ s Z → R.Key FR.⇒ Tsr Z s
onesᴿ s Z = linᴿ (F.gen (map s [] (BF.gen (inj₁ (const s 1))))) FR.∘ FR.!
