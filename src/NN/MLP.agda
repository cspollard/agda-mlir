{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Multilayer perceptrons, in the surface syntax (Surface.Linalg), for
-- any sizes.
--
--   dense x (W , b)  =  x W + b,   x a batch (batch × in)
--   relu x           =  pointwise max(x, 0)
--   mlp₂             =  fun₂ λ x p → dense (relu (dense x (fst p))) (snd p)
--
-- dense and relu are functions on terms, so they compose with the
-- surface syntax; mlp₂ is a closed program (a morphism of 𝓕 Linalg).
-- `dense` is a named matmul (Signature.Linalg.Named) followed by a map
-- broadcasting the bias along the batch (index map π₂ⁱ).  Laws:
-- dense-entry gives each entry as  b k + Σ_j x(i,j) W(j,k)  in any
-- semiring (from matmul-entry).
------------------------------------------------------------------------

module NN.MLP where

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)

open import Syntax.Ty using (Obj; Scalar; _×_)
open import Linear.Index using (ι; _⊗_; π₂ⁱ)
open import Linear.Index.Affine using (fromⁱ)
open import Signature.Arith using (isFloat)
open import Signature.Real using (RealOps)
open import Signature.Linalg using (Tsr; module Reference)
import Signature.Linalg.Named as N
open import Syntax.Free Signature.Linalg.Linalg using (_⇒_)
open import Surface.Linalg
  using (Tm; fun₂; fst; snd; map₁; map₂; id′; matmul; lit; _+_; max)

-- A batch of b rows of n features.
Batch : ℕ → ℕ → Scalar → Obj
Batch b n s = Tsr (ι b ⊗ ι n) s

-- The weights and bias of a dense layer n → m.
Dense : ℕ → ℕ → Scalar → Obj
Dense n m s = Tsr (ι n ⊗ ι m) s × Tsr (ι m) s

module _ {s : Scalar} {Γ} where

  -- x W + b, the bias broadcast along the batch.
  dense : ∀ {b n m} → Tm Γ (Batch b n s) → Tm Γ (Dense n m s) → Tm Γ (Batch b m s)
  dense x p = map₂ id′ (fromⁱ π₂ⁱ) (λ a c → a + c) (matmul x (fst p)) (snd p)

  relu : .{fl : True (isFloat s)} → ∀ {Z} → Tm Γ (Tsr Z s) → Tm Γ (Tsr Z s)
  relu {fl} x = map₁ id′ (λ a → max {fl = fl} a (lit 0)) x

module _ (s : Scalar) .(fl : True (isFloat s)) where

  -- Parameters of a two-layer MLP n → h → m.
  Params₂ : ℕ → ℕ → ℕ → Obj
  Params₂ n h m = Dense n h s × Dense h m s

  -- Logits of a batch.
  mlp₂ : ∀ b n h m → Batch b n s × Params₂ n h m ⇒ Batch b m s
  mlp₂ b n h m = fun₂ λ x p → dense (relu {fl = fl} (dense x (fst p))) (snd p)

------------------------------------------------------------------------
-- Laws

module Laws {c ℓ} (Rs : Scalar → Semiring c ℓ) (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) where
  open Reference (λ s → Semiring.rawSemiring (Rs s)) ops
  open N.Laws Rs ops using (matmul-entry)
  open import Linear.Sum.Base using (∑)
  import Linear.Shape as Sh

  private
    module R s = Semiring (Rs s)

  -- Each entry of a dense layer: the bias plus a dot product.
  dense-entry : ∀ s b n m x W bias i k →
    R._≈_ s (⟦ fun₂ (λ x p → dense {s = s} {b = b} {n} {m} x p) ⟧ (x , W , bias) (i , k))
            (R._+_ s (∑ (R.rawSemiring s) (Sh.ι n) (λ j → R._*_ s (x (i , j)) (W (j , k)))) (bias k))
  dense-entry s b n m x W bias i k =
    R.+-congʳ s (matmul-entry s b n m x W i k)
