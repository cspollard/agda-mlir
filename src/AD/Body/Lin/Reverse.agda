{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Reverse mode D⃖ for scalar bodies (ADPlan.md, Stage 3): the instance
-- of AD.Lin.Reverse at Body, the linear generators ΛB with their
-- transposes (AD.Body.Lin.Λᵀ) and the linear derivatives Dᴸ of
-- AD.Body.Lin.Tangent.  D⃖ f is (f , (tan f)ᵀ) up to ≈ˡ (D⃖≡), and the
-- adjoint law of (tan f)ᵀ is AD.Body.Lin.Adjoint.adjoint.
------------------------------------------------------------------------

module AD.Body.Lin.Reverse where

open import Signature.Real using (Body)
open import AD.Body.Lin using (ΛB; Λᵀ)
open import AD.Body.Lin.Tangent using (Dᴸ)
open import AD.Lin.Reverse {Body} ΛB public
open With Λᵀ Dᴸ public
