{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Stochastic gradient descent over the full signature (M6).
--
-- sgd A k d : A × A ⇒ A updates parameters p by gradients g, leaf by
-- leaf, p − (k/d)·g on float tensors and scalars (other leaves are
-- kept).  step turns a loss on data and parameters into one SGD step,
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

-- One step on a batch D, learning rate k/d, for a rank-0 loss.
step : ∀ {D P s} → 𝟙 ⇒ Tsr 𝟏 s → D × P ⇒ Tsr 𝟏 s → ℕ → ℕ → Maybe (D × P ⇒ P)
step {P = P} one loss k d =
  grad one loss >>= λ g → just (sgd P k d ∘ ⟨ π₂ , π₂ ∘ g ⟩)
