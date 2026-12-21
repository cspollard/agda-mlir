{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- `grad`: the reverse mode used by the generator, tests and training.
-- It is the emission E^op of the transposed linear part of forward mode
-- (AD.Full.Lin.Emit, `Rᵉ`; ADPlan.md, Stage 3b.4), followed by fusion
-- of the derivative through its shared values (`optimise` = fuseˢ,
-- Signature.Full.Theory), which keeps the value (AD.Full.Theory).
--
-- Until 2026-12-19 a flag `useLin` chose between this and the
-- hand-written reverse derivative `Rᵒ`; the flag and `Rᵒ` are gone
-- (ADPlan.md, 3b.5).
------------------------------------------------------------------------

module AD.Select where

open import Data.Maybe.Base using (Maybe) renaming (map to mapᴹ)
open import Syntax.Ty using (Obj; 𝟙)
open import Signature.Full using (Σ)
open import Syntax.Free Σ using (_⇒_)
open import Signature.Full.Theory using (fuseˢ)
import AD.Full.Lin.Emit as New

optimise : ∀ {A B} → A ⇒ B → A ⇒ B
optimise = fuseˢ

grad : ∀ {A B} → 𝟙 ⇒ B → A ⇒ B → Maybe (A ⇒ A)
grad one f = mapᴹ optimise (New.gradᵉ one f)
