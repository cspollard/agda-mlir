{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forward mode D⃗ for the Linalg generators (ADPlan.md, Stage 2): the
-- instance of AD.Lin.Forward at Linalg and ΛL, with the linear
-- derivatives of AD.Linalg.Lin.Tangent.  D⃗ f = (f , tan f) (D⃗≡).
------------------------------------------------------------------------

module AD.Linalg.Lin.Forward where

open import Signature.Linalg using (Linalg)
open import AD.Linalg.Lin using (ΛL)
open import AD.Linalg.Lin.Tangent using (Dᴸ)
open import AD.Lin.Forward {Linalg} ΛL public
open With Dᴸ public
