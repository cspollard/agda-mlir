{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The transpose `Λᵀ` of each Linalg linear generator (ADPlan.md,
-- Stage 3), a linear term over the generator's own primal context:
--
--   lmap s fs b      ltrans s fs b  (the weighted scatter)
--   ltrans s fs b    lmap s fs b
--   lreduce s g      lgather s (fromⁱ g)   (broadcast through g)
--   lscatter s g     lgather s g
--   lgather s g      lscatter s g
--   lmask s g        itself (a diagonal)
--
-- `Λᵀ` is not an involution on ≈ˡ (the transpose of lgather is
-- lscatter, not lreduce), and nothing needs it.  The adjoint law of each
-- is AD.Linalg.Lin.Adjoint.
------------------------------------------------------------------------

module AD.Linalg.Lin.Transpose where

open import Syntax.Ty
open import Signature.Linalg using (Linalg)
open import Linear.Index.Affine using (fromⁱ)
open import AD.Linalg.Lin
open import Syntax.Free Linalg using (id)
open import Syntax.Lin.Core Linalg ΛLSig

Λᵀ : ∀ {P X Y} → ΛL P X Y → Lin P Y X
Λᵀ (lmap s fs b)    = lgen (ltrans s fs b) id
Λᵀ (ltrans s fs b)  = lgen (lmap s fs b) id
Λᵀ (lreduce s g)    = lgen (lgather s (fromⁱ g)) id
Λᵀ (lscatter s g)   = lgen (lgather s g) id
Λᵀ (lgather s g)    = lgen (lscatter s g) id
Λᵀ (lmask s g)      = lgen (lmask s g) id
