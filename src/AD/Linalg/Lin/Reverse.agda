{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Reverse mode D⃖ for the Linalg generators (ADPlan.md, Stage 3): the
-- instance of AD.Lin.Reverse at Linalg, the linear generators ΛL with
-- their transposes (AD.Linalg.Lin.Transpose) and the linear derivatives
-- Dᴸ of AD.Linalg.Lin.Tangent.  No reverse rule is written: D⃖ is the
-- universal functor with generators (σ , (Dᴸ σ)ᵀ), and
--
--   D⃖≡ f : D⃖ f = (f , (tan f)ᵀ)     (up to ≈ˡ)
--
-- says that its linear part is the transpose of that of D⃗ f
-- (AD.Linalg.Lin.Forward.D⃗≡).  Its meaning is the adjoint law
-- AD.Linalg.Lin.Adjoint.adjoint of (tan f)ᵀ.
------------------------------------------------------------------------

module AD.Linalg.Lin.Reverse where

open import Signature.Linalg using (Linalg)
open import AD.Linalg.Lin using (ΛL)
open import AD.Linalg.Lin.Tangent using (Dᴸ)
open import AD.Linalg.Lin.Transpose using (Λᵀ)
open import AD.Lin.Reverse {Linalg} ΛL public
open With Λᵀ Dᴸ public
