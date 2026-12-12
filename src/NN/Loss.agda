{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Softmax cross-entropy, averaged over a batch (M6 training loss).
--
-- For logits z and target distributions y (rows of b × m):
--
--   L(z, y) = (1/b) Σᵢ ( logΣⱼ exp zᵢⱼ − Σⱼ yᵢⱼ zᵢⱼ ),
--
-- with the log-sum-exp computed stably as  mᵢ + log Σⱼ exp (zᵢⱼ − mᵢ),
-- mᵢ the row maximum.  (When every row of y sums to 1 this is the usual
-- −(1/b) Σ yᵢⱼ log softmax(z)ᵢⱼ; its gradient in z is
-- (softmax z − y) / b, which AD.Full derives.)
------------------------------------------------------------------------

module NN.Loss where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Nat.Base using (ℕ)
open import Syntax.Ty
open import Linear.Index hiding (⟦_⟧)
open import Linear.Index.Affine using (idᵃ; fromⁱ)
open import Signature.Arith using (S; isFloat)
open import Signature.Linalg
import Syntax.Free Linalg as F
open F using (_⇒_)
import Surface.Linalg as Su
open Su using (fun₂; let′; map₁; map₂; map₃; sum[_]; max[_]; id′; lit; _+_; _*_)

Batch : ℕ → ℕ → Scalar → Obj
Batch b n s = Tsr (ι b ⊗ ι n) s

module _ (s : Scalar) .(fl : True (isFloat s)) where
  open Su.Float s fl using (exp; log; _-_; _/_)

  crossEntropy : ∀ b m → Batch b m s × Batch b m s ⇒ Tsr 𝟏 s
  crossEntropy b m = fun₂ λ z y →
    let′ mx  ≔ max[ π₁ⁱ ] {both fl _} z ⨾
    let′ se  ≔ sum[ π₁ⁱ ] (map₂ id′ (fromⁱ π₁ⁱ) (λ a t → exp (a - t)) z mx) ⨾
    let′ zy  ≔ sum[ π₁ⁱ ] (map₂ id′ id′ (λ a t → a * t) z y) ⨾
    let′ per ≔ map₃ id′ id′ id′ (λ l t d → log l + t - d) se mx zy ⨾
    map₁ id′ (λ t → t / lit b) (sum[ unit ] per)
