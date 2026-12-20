{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Layer normalisation over the last axis (PLAN.md §4, "Set, graph and
-- attention models", step 6).  On x : Batch n d, with parameters
-- γ, β : Tsr (ι d):
--
--   μ(i)   = (Σⱼ x(i, j)) / d
--   c(i,j) = x(i, j) − μ(i)
--   v(i)   = (Σⱼ c(i, j)²) / d
--   y(i,j) = c(i, j) / √(v(i) + ε) · γ(j) + β(j)
--
-- ε = 1 / 100000, computed in the scalar type (a rounded constant in
-- f32; PLAN.md §1.8).  γ starts at 1 and β at 0.  Layer norm is
-- separate from the blocks of NN.Transformer, as Yun et al. omit it.
-- μ, c and v are let-bound, so each is computed once.
------------------------------------------------------------------------

module NN.LayerNorm where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Nat.Base using (ℕ)

open import Syntax.Ty using (Obj; Scalar; _×_)
open import Linear.Index using (ι; _⊗_; π₁ⁱ; π₂ⁱ)
open import Linear.Index.Affine using (fromⁱ)
open import Signature.Arith using (isFloat)
open import Signature.Linalg using (Tsr)
open import Surface.Linalg
  using (Tm; Cx; _▸_; _,_; bind; var; here; there; fst; snd; map₁; map₂; map₃; id′; sum[_]; lit; _+_; _*_)
open import NN.MLP using (Batch)
open import NN.Layer using (Layer; onesᴿ; zerosᴿ)
import NN.Random as Rnd
import Syntax.Free Rnd.LI as FR

module _ (s : Scalar) .(fl : True (isFloat s)) where
  open import Surface.Linalg using (module Float)
  open Float s fl using (_-_; _/_; sqrt)

  -- The stages, each in the context of the ones before
  -- (Γ ▸ (x , γ , β) ▸ μ ▸ c ▸ v); the inputs are bound first.
  module _ {n d : ℕ} where
    LI M C : Obj
    LI = Batch n d s × (Tsr (ι d) s × Tsr (ι d) s)
    M  = Tsr (ι n) s
    C  = Batch n d s

    μᵗ : ∀ {Γ} → Tm (Γ ▸ LI) M
    μᵗ = map₁ id′ (λ a → a / lit d) (sum[ π₁ⁱ {ι n} {ι d} ] {_} (fst (var here)))

    cᵗ : ∀ {Γ} → Tm (Γ ▸ LI ▸ M) C
    cᵗ = map₂ id′ (fromⁱ π₁ⁱ) (λ a m → a - m) (fst (var (there here))) (var here)

    vᵗ : ∀ {Γ} → Tm (Γ ▸ LI ▸ M ▸ C) M
    vᵗ = map₁ id′ (λ a → a / lit d) (sum[ π₁ⁱ {ι n} {ι d} ] {_} (map₁ id′ (λ a → a * a) (var here)))

    yᵗ : ∀ {Γ} → Tm (Γ ▸ LI ▸ M ▸ C ▸ M) (Batch n d s)
    yᵗ = map₃ id′ (fromⁱ π₂ⁱ) (fromⁱ π₂ⁱ) (λ a g b → a * g + b)
           (map₂ id′ (fromⁱ π₁ⁱ) (λ a w → a / sqrt (w + (lit 1 / lit 100000))) (var (there here)) (var here))
           (fst (snd (var (there (there (there here)))))) (snd (snd (var (there (there (there here))))))

    lnᵗ : ∀ {Γ} → Tm Γ (Batch n d s) → Tm Γ (Tsr (ι d) s × Tsr (ι d) s) → Tm Γ (Batch n d s)
    lnᵗ x p = bind (x , p) (bind μᵗ (bind cᵗ (bind vᵗ yᵗ)))

  layerNorm : ∀ n d → Layer (Batch n d s) (Batch n d s)
  layerNorm n d = record
    { Par  = Tsr (ι d) s × Tsr (ι d) s
    ; fwd  = lnᵗ
    ; init = FR.⟨ onesᴿ s (ι d) , zerosᴿ s (ι d) ⟩
    }
