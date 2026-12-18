{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Which reverse mode `grad` is (ADPlan.md, Stage 3b.4): the hand-written
-- reverse derivative of AD.Full (`Rᵒ`, symbolic zeros), or the emission
-- E^op of the transposed linear part of forward mode
-- (AD.Full.Lin.Emit).  Both have the type of AD.Reverse.grad and agree
-- up to floating point.  Flip `useLin` and rebuild the generator to
-- compare them (README.md, "Reverse mode").  Retiring the first is 3b.5.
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
useLin = false

grad : ∀ {A B} → 𝟙 ⇒ B → A ⇒ B → Maybe (A ⇒ A)
grad one f = if useLin then New.gradᵉ one f else Old.grad one f
