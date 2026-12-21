{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Stochastic gradient descent over the full signature (M6).
--
-- sgd A k d : A × A ⇒ A updates parameters p by gradients g, leaf by
-- leaf, p − (k/d)·g on float tensors and scalars (other leaves are
-- kept).  An Optimiser packages an update with its state (SGD has
-- none); keepᵒ and _⊗ᵒ_ (the optimiser of no parameters, and of a pair,
-- componentwise) build optimisers over a parameter object from leaf
-- ones (NN.Adam); step turns a loss on data and parameters into one optimiser step,
-- its gradient from grad (AD.Select; nothing if some generator has no
-- reverse rule).
------------------------------------------------------------------------

module NN.Train where

open import Data.Maybe.Base using (Maybe; just; _>>=_)
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (inj₁; inj₂)

open import Data.Bool.Base using () renaming (T to True)

open import Syntax.Ty
open import Linear.Index using (𝟏)
open import Signature.Arith using (S; isFloat)
open import Signature.Real using (Body)
open import Signature.Linalg using (Linalg; Tsr)
open import Signature.Full using (Σ)
import Syntax.Free Body as BF
import Syntax.Free Linalg as FL
open import Syntax.Free Σ hiding (Δ)
open import AD.Select using (grad)
import Surface.Linalg as Su
module B = Su.B

private
  lin : ∀ {X Y} → X FL.⇒ Y → X ⇒ Y
  lin = Syntax.Free.Subst.rename Linalg Σ (λ g → inj₂ (inj₁ g))
    where import Syntax.Free.Subst

  embed : ∀ {X Y} → X BF.⇒ Y → X ⇒ Y
  embed = Syntax.Free.Subst.⟪_⟫ Body Σ (λ g → gen (inj₁ (inj₁ g)))
    where import Syntax.Free.Subst

  module _ (s : Scalar) .(fl : True (isFloat s)) (k d : ℕ) where
    open Su.Float s fl using (_-_; _/_)
    open Su using (lit; _*_)

    -- p − (k·g)/d
    upd : ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s) → B.Tm Γ (S s)
    upd p g = p - lit k * g / lit d

    updT : ∀ Z → Tsr Z s × Tsr Z s ⇒ Tsr Z s
    updT Z = lin (Su.fun₂ λ p g → Su.map₂ Su.id′ Su.id′ (λ a b → upd a b) p g)

    updS : S s × S s ⇒ S s
    updS = embed (B.fun₂ λ p g → upd p g)

sgd : ∀ A → ℕ → ℕ → A × A ⇒ A
sgd 𝟙                k d = !
sgd (‵ tensor Z f32) k d = updT f32 _ k d Z
sgd (‵ tensor Z f64) k d = updT f64 _ k d Z
sgd (‵ scalar f32)   k d = updS f32 _ k d
sgd (‵ scalar f64)   k d = updS f64 _ k d
sgd (‵ _)            k d = π₁
sgd (A × C)          k d =
  ⟨ sgd A k d ∘ ⟨ π₁ ∘ π₁ , π₁ ∘ π₂ ⟩ , sgd C k d ∘ ⟨ π₂ ∘ π₁ , π₂ ∘ π₂ ⟩ ⟩

-- An optimiser for parameters P: its state, the initial state, and
-- the update from parameters, state and gradient.  SGD has no state;
-- Adam (NN.Adam) keeps its moments and the powers of its decays.
record Optimiser (P : Obj) : Set where
  field
    State  : Obj
    state₀ : 𝟙 ⇒ State
    update : (P × State) × P ⇒ P × State
open Optimiser public

-- Leave the parameters as they are.
keepᵒ : ∀ P → Optimiser P
keepᵒ P = record { State = 𝟙 ; state₀ = ! ; update = ⟨ π₁ ∘ π₁ , ! ⟩ }

-- Optimise a pair of parameter objects componentwise.
infixr 7 _⊗ᵒ_
_⊗ᵒ_ : ∀ {A B} → Optimiser A → Optimiser B → Optimiser (A × B)
a ⊗ᵒ b = record
  { State  = State a × State b
  ; state₀ = ⟨ state₀ a , state₀ b ⟩
  ; update = ⟨ ⟨ π₁ ∘ π₁ , π₁ ∘ π₂ ⟩ , ⟨ π₂ ∘ π₁ , π₂ ∘ π₂ ⟩ ⟩
           ∘ ⟨ update a ∘ ⟨ ⟨ π₁ ∘ π₁ ∘ π₁ , π₁ ∘ π₂ ∘ π₁ ⟩ , π₁ ∘ π₂ ⟩
             , update b ∘ ⟨ ⟨ π₂ ∘ π₁ ∘ π₁ , π₂ ∘ π₂ ∘ π₁ ⟩ , π₂ ∘ π₂ ⟩ ⟩
  }

-- SGD, learning rate k/d.
SGD : ∀ P → ℕ → ℕ → Optimiser P
SGD P k d = record
  { State = 𝟙 ; state₀ = ! ; update = ⟨ sgd P k d ∘ ⟨ π₁ ∘ π₁ , π₂ ⟩ , ! ⟩ }

-- One optimiser step on a batch D, for a rank-0 loss (nothing if the
-- loss has no gradient).
step : ∀ {D P s} → 𝟙 ⇒ Tsr 𝟏 s → D × P ⇒ Tsr 𝟏 s → (o : Optimiser P) →
       Maybe (D × (P × State o) ⇒ P × State o)
step one loss o =
  grad one loss >>= λ g → just (update o ∘ ⟨ π₂ , π₂ ∘ g ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩ ⟩)
