{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Which reverse mode `grad` is (ADPlan.md, Stage 3b.4): the emission
-- E^op of the transposed linear part of forward mode (AD.Full.Lin.Emit,
-- `Rᵉ`; the default since 2026-12-19), or the hand-written reverse
-- derivative of AD.Full (`Rᵒ`, symbolic zeros).  Both have the type of
-- AD.Reverse.grad and agree up to floating point.  Set `useLin` to
-- `false` and rebuild the generator to compare them (README.md,
-- "Reverse mode").  Retiring `Rᵒ` is 3b.5.
------------------------------------------------------------------------

module AD.Select where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Maybe.Base using (Maybe)
open import Syntax.Ty using (Obj; 𝟙)
open import Signature.Full using (Σ)
open import Syntax.Free Σ using (_⇒_)
import AD.Full as Old
import AD.Full.Lin.Emit as New

useLin : Bool
useLin = true

grad : ∀ {A B} → 𝟙 ⇒ B → A ⇒ B → Maybe (A ⇒ A)
grad one f = if useLin then New.gradᵉ one f else Old.grad one f
