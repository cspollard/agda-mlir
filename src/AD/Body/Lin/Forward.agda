{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forward mode D⃗ for scalar bodies (ADPlan.md, Stage 2): the instance
-- of AD.Lin.Forward at Body and the linear generators ΛB, with the
-- linear derivatives Dᴸ of AD.Body.Lin.Tangent.  D⃗ f = (f , tan f)
-- (D⃗≡).
------------------------------------------------------------------------

module AD.Body.Lin.Forward where

open import Signature.Real using (Body)
open import AD.Body.Lin using (ΛB)
open import AD.Body.Lin.Tangent using (Dᴸ)
open import AD.Lin.Forward {Body} ΛB public
open With Dᴸ public
