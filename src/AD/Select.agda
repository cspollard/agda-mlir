{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- `grad`: the reverse mode used by the generator, tests and training.
-- It is the emission E^op of the transposed linear part of forward mode
-- (AD.Full.Lin.Emit, `Rᵉ`; ADPlan.md, Stage 3b.4).
--
-- Until 2026-12-19 a flag `useLin` chose between this and the
-- hand-written reverse derivative `Rᵒ`; the flag and `Rᵒ` are gone
-- (ADPlan.md, 3b.5).
------------------------------------------------------------------------

module AD.Select where

open import Data.Maybe.Base using (Maybe)
open import Syntax.Ty using (Obj; 𝟙)
open import Signature.Full using (Σ)
open import Syntax.Free Σ using (_⇒_)
import AD.Full.Lin.Emit as New

grad : ∀ {A B} → 𝟙 ⇒ B → A ⇒ B → Maybe (A ⇒ A)
grad = New.gradᵉ
