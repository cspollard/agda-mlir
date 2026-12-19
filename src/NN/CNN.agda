{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A small convolutional network, in the surface syntax (Surface.Linalg), for any
-- sizes:
--
--   x (b × H × W × c)  ─conv kh×kw, f filters, + bias─▶  b × OH × OW × f
--                      ─relu─▶
--                      ─max-pool 2×2, stride 2─▶         b × PH × PW × f
--                      ─dense (einsum bhwc,hwck->bk) + bias─▶  b × m
--
-- Sizes are given as the pooled extents PH = suc ph, PW = suc pw; then
-- the conv output is OH = suc (2 ⋆ ph + 1) = 2·PH, and the input
-- H = suc (OH-1 + kh) (Signature.Linalg.Conv's Ext), all by computation.
-- The dense layer contracts over (h, w, c) directly, so no reshape is
-- needed: its weights are a PH × PW × f × m tensor, i.e. the usual
-- flattened (PH·PW·f) × m matrix in row-major order.
--
-- cnn = model (conv ⊳ relu ⊳ pool ▹ dense), with the layers of NN.Layer;
-- cnn-unfold states it as one surface term, by refl.
--
-- Laws: conv2d-entry and maxPool2d's (Signature.Linalg.Conv), and the
-- einsum law (Signature.Linalg.Named), apply to the parts.
------------------------------------------------------------------------

module NN.CNN where

open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ; suc) renaming (_+_ to _+ℕ_; _*_ to _·_)
open import Data.Product.Base using (_,_)

open import Syntax.Ty using (Obj; Scalar; _×_)
open import Linear.Index using (Prod; ι; _⊗_; here; right; π₂ⁱ)
open import Linear.Index.Affine using (fromⁱ; ax; _⋆_)
open import Signature.Arith using (isFloat)
open import Signature.Linalg using (Tsr)
open import Signature.Linalg.Conv using (Ext; Out₄)
open import Syntax.Free Signature.Linalg.Linalg using (_⇒_)
open import Surface.Linalg
  using (Tm; ⟨⟩; _,_; fun₂; fst; snd; map₂; id′; _+_; conv2d; maxPool2d; einsumˢ)
open import NN.MLP using (relu)
open import NN.Layer using (Layer; _▹_; _⊳_; model; zerosᴿ)
import NN.Random as Rnd
import Syntax.Free Rnd.LI as FR
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

module _ (s : Scalar) .(fl : True (isFloat s)) where

  -- Shapes, from the pooled extents (suc ph) × (suc pw).
  module Sizes (b c f kh kw ph pw m : ℕ) where
    oh ow : ℕ               -- conv output extents, minus one
    oh = 2 ⋆ ph +ℕ 1         -- so that suc oh is the pool's input extent
    ow = 2 ⋆ pw +ℕ 1

    Input : Prod
    Input = ι b ⊗ ι (Ext 1 oh kh) ⊗ ι (Ext 1 ow kw) ⊗ ι c

    Kernel : Prod
    Kernel = ι (suc kh) ⊗ ι (suc kw) ⊗ ι c ⊗ ι f

    Conved : Prod
    Conved = Out₄ b oh ow f

    Pooled : Prod
    Pooled = Out₄ b ph pw f

    Dense : Prod
    Dense = ι (suc ph) ⊗ ι (suc pw) ⊗ ι f ⊗ ι m

    Params : Obj
    Params = (Tsr Kernel s × Tsr (ι f) s) × (Tsr Dense s × Tsr (ι m) s)

  module _ {b c f kh kw ph pw m : ℕ} where
    open Sizes b c f kh kw ph pw m

    -- Add a per-channel bias (the last axis).
    chanBias : ∀ {Γ n h w} → Tm Γ (Tsr (ι n ⊗ ι h ⊗ ι w ⊗ ι f) s) → Tm Γ (Tsr (ι f) s) →
               Tm Γ (Tsr (ι n ⊗ ι h ⊗ ι w ⊗ ι f) s)
    chanBias y bias = map₂ id′ (ax (right (right (right here)))) (λ a c → a + c) y bias

    convᵗ : ∀ {Γ} → Tm Γ (Tsr Input s) → Tm Γ (Tsr Kernel s × Tsr (ι f) s) → Tm Γ (Tsr Conved s)
    convᵗ x p = chanBias (conv2d 1 1 x (fst p)) (snd p)

    pool : ∀ {Γ} → Tm Γ (Tsr Conved s) → Tm Γ (Tsr Pooled s)
    pool y = maxPool2d {fl = fl} 2 2 {kh = 1} {kw = 1} y

    -- Contract over (h, w, c), then add the bias.
    denseᵗ : ∀ {Γ} → Tm Γ (Tsr Pooled s) → Tm Γ (Tsr Dense s × Tsr (ι m) s) → Tm Γ (Tsr (ι b ⊗ ι m) s)
    denseᵗ y p =
      map₂ id′ (fromⁱ π₂ⁱ) (λ a c → a + c)
        (einsumˢ "bhwc,hwck->bk"
           (('b' , b) ∷ ('h' , suc ph) ∷ ('w' , suc pw) ∷ ('c' , f) ∷ ('k' , m) ∷ [])
           (y , fst p , ⟨⟩))
        (snd p)

    -- The layers: He initialisation for the weights (fan-ins kh·kw·c
    -- and ph·pw·f), zeros for the biases.
    conv : Layer (Tsr Input s) (Tsr Conved s)
    conv = record
      { Par  = Tsr Kernel s × Tsr (ι f) s
      ; fwd  = convᵗ
      ; init = FR.⟨ Rnd.he Kernel s {fl} (suc kh · suc kw · c) , zerosᴿ s (ι f) ⟩
      }

    dense : Layer (Tsr Pooled s) (Tsr (ι b ⊗ ι m) s)
    dense = record
      { Par  = Tsr Dense s × Tsr (ι m) s
      ; fwd  = denseᵗ
      ; init = FR.⟨ Rnd.he Dense s {fl} (suc ph · suc pw · f) , zerosᴿ s (ι m) ⟩
      }

    -- The network, as a layer.
    net : Layer (Tsr Input s) (Tsr (ι b ⊗ ι m) s)
    net = conv ⊳ relu {fl = fl} ⊳ pool ▹ dense

    -- Logits of a batch.
    cnn : Tsr Input s × Params ⇒ Tsr (ι b ⊗ ι m) s
    cnn = model net

    cnn-unfold : cnn ≡ fun₂ λ x p → denseᵗ (pool (relu {fl = fl} (convᵗ x (fst p)))) (snd p)
    cnn-unfold = refl
