{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Reverse mode D⃖ for the full signature (ADPlan.md, Stage 3b.1): the
-- instance of AD.Lin.Reverse at Signature.Full, with the linear
-- generators ΛF, their transposes Λᵀ and the linear derivatives Dᴸ of
-- AD.Full.Lin.  As for Body and Linalg, no reverse rule is written:
--
--   D⃖≡ f : D⃖ f = (f , (tan f)ᵀ)     (up to ≈ˡ).
------------------------------------------------------------------------

module AD.Full.Lin.Reverse where

open import Signature.Full using (Σ)
open import AD.Full.Lin using (ΛF; Dᴸ; Λᵀ)
open import AD.Lin.Reverse {Σ} ΛF public
open With Λᵀ Dᴸ public
