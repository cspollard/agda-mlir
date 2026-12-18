{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forward mode D⃗ for the full signature (ADPlan.md, Stage 3b.1): the
-- instance of AD.Lin.Forward at Signature.Full and ΛF, with the linear
-- derivatives of AD.Full.Lin.  D⃗ f = (f , tan f) (D⃗≡).  That `tan f`
-- is the semantic tangent is AD.Full.Lin.Correct.
------------------------------------------------------------------------

module AD.Full.Lin.Forward where

open import Signature.Full using (Σ)
open import AD.Full.Lin using (ΛF; Dᴸ)
open import AD.Lin.Forward {Σ} ΛF public
open With Dᴸ public
