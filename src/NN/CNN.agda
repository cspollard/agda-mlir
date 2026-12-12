{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A small convolutional network, as a morphism of 𝓕 Linalg, for any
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
-- Laws: conv2d-entry and maxPool2d's (Signature.Linalg.Conv), and the
-- einsum law (Signature.Linalg.Named), apply to the parts.
------------------------------------------------------------------------

module NN.CNN where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Char.Base using (Char)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁)

open import Syntax.Ty
open import Linear.Index using (Prod; ι; _⊗_; here; left; right; π₂ⁱ)
open import Linear.Index.Affine using (idᵃ; fromⁱ; ax; _⋆_)
open import Signature.Arith using (S; isFloat)
open import Signature.Real using (Body)
open import Signature.Linalg
open import Signature.Linalg.Einsum using (einsumˢ)
open import Signature.Linalg.Conv using (conv2d; maxPool2d; Ext; Out₄)
open import NN.MLP using (add₂; relu)
import Syntax.Free Linalg as F
open F using (_⇒_)

module _ (s : Scalar) .(fl : True (isFloat s)) where

  -- Shapes, from the pooled extents (suc ph) × (suc pw).
  module Sizes (b c f kh kw ph pw m : ℕ) where
    oh ow : ℕ               -- conv output extents, minus one
    oh = 2 ⋆ ph + 1         -- so that suc oh is the pool's input extent
    ow = 2 ⋆ pw + 1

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
    chanBias : ∀ {n h w} → Tsr (ι n ⊗ ι h ⊗ ι w ⊗ ι f) s × Tsr (ι f) s ⇒ Tsr (ι n ⊗ ι h ⊗ ι w ⊗ ι f) s
    chanBias = F.gen (map s (idᵃ _ ∷ ax (right (right (right here))) ∷ []) (add₂ s))
               F.∘ F.⟨ F.π₁ , F.⟨ F.π₂ , F.! ⟩ ⟩

    conv : Tsr Input s × (Tsr Kernel s × Tsr (ι f) s) ⇒ Tsr Conved s
    conv = chanBias F.∘ F.⟨ F.gen (conv2d s 1 1) F.∘ F.⟨ F.π₁ , F.⟨ F.π₁ F.∘ F.π₂ , F.! ⟩ ⟩
                          , F.π₂ F.∘ F.π₂ ⟩

    pool : Tsr Conved s ⇒ Tsr Pooled s
    pool = maxPool2d s fl 2 2 {kh = 1} {kw = 1}

    -- Contract over (h, w, c), then add the bias.
    dense : Tsr Pooled s × (Tsr Dense s × Tsr (ι m) s) ⇒ Tsr (ι b ⊗ ι m) s
    dense =
      F.gen (map s (idᵃ _ ∷ fromⁱ π₂ⁱ ∷ []) (add₂ s))
      F.∘ F.⟨ F.gen (einsumˢ s "bhwc,hwck->bk"
                       (('b' , b) ∷ ('h' , suc ph) ∷ ('w' , suc pw) ∷ ('c' , f) ∷ ('k' , m) ∷ []))
              F.∘ F.⟨ F.π₁ , F.⟨ F.π₁ F.∘ F.π₂ , F.! ⟩ ⟩
            , F.⟨ F.π₂ F.∘ F.π₂ , F.! ⟩ ⟩

    -- Logits of a batch.
    cnn : Tsr Input s × Params ⇒ Tsr (ι b ⊗ ι m) s
    cnn = dense F.∘ F.⟨ pool F.∘ relu s fl F.∘ conv F.∘ F.⟨ F.π₁ , F.π₁ F.∘ F.π₂ ⟩
                      , F.π₂ F.∘ F.π₂ ⟩
