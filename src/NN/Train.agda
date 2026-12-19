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

open import Syntax.Ty
open import Linear.Index using (𝟏)
open import Linear.Index.Affine using (idᵃ)
open import Signature.Arith using (S; mul; const)
open import Signature.Real using (Body; sub; div)
open import Signature.Linalg using (Linalg; map; []; _∷_; Tsr)
open import Signature.Full using (Σ)
import Syntax.Free Body as B
open import Syntax.Free Σ hiding (Δ)
open import AD.Select using (grad)

private
  L : ∀ {X Y} → Linalg X Y → X ⇒ Y
  L g = gen (inj₂ (inj₁ g))

  embed : ∀ {X Y} → X B.⇒ Y → X ⇒ Y
  embed = Syntax.Free.Subst.⟪_⟫ Body Σ (λ g → gen (inj₁ (inj₁ g)))
    where import Syntax.Free.Subst

  -- p − (k·g)/d on the first two arguments.
  upd : ∀ s .{fl} {X} → ℕ → ℕ → (X B.⇒ S s) → (X B.⇒ S s) → X B.⇒ S s
  upd s {fl} k d p g =
    B.gen (inj₂ (sub s {fl})) B.∘
      B.⟨ p , B.gen (inj₂ (div s {fl})) B.∘
                B.⟨ B.gen (inj₁ (mul s)) B.∘ B.⟨ B.gen (inj₁ (const s k)) B.∘ B.! , g ⟩
                  , B.gen (inj₁ (const s d)) B.∘ B.! ⟩ ⟩

  updT : ∀ s .{fl} Z → ℕ → ℕ → Tsr Z s × Tsr Z s ⇒ Tsr Z s
  updT s {fl} Z k d =
    L (map s (idᵃ Z ∷ idᵃ Z ∷ []) (upd s {fl} k d B.π₁ (B.π₁ B.∘ B.π₂))) ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩

sgd : ∀ A → ℕ → ℕ → A × A ⇒ A
sgd 𝟙                k d = !
sgd (‵ tensor Z f32) k d = updT f32 Z k d
sgd (‵ tensor Z f64) k d = updT f64 Z k d
sgd (‵ scalar f32)   k d = embed (upd f32 k d B.π₁ B.π₂)
sgd (‵ scalar f64)   k d = embed (upd f64 k d B.π₁ B.π₂)
sgd (‵ _)            k d = π₁
sgd (A × C)          k d =
  ⟨ sgd A k d ∘ ⟨ π₁ ∘ π₁ , π₁ ∘ π₂ ⟩ , sgd C k d ∘ ⟨ π₂ ∘ π₁ , π₂ ∘ π₂ ⟩ ⟩

-- One step on a batch D, learning rate k/d, for a rank-0 loss.
step : ∀ {D P s} → 𝟙 ⇒ Tsr 𝟏 s → D × P ⇒ Tsr 𝟏 s → ℕ → ℕ → Maybe (D × P ⇒ P)
step {P = P} one loss k d =
  grad one loss >>= λ g → just (sgd P k d ∘ ⟨ π₂ , π₂ ∘ g ⟩)
