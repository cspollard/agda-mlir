{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Tangent types for AD (ADPlan.md): the linear object over each
-- object of the free cartesian category.  A float scalar or float
-- tensor has itself as tangent; an integer or boolean type has the
-- zero object (no tangent), so integer index arithmetic carries no
-- tangent code; products go to ⊕ and the terminal object to 𝟘.
------------------------------------------------------------------------

module AD.Tan where

open import Data.Bool.Base using (if_then_else_)
open import Syntax.Ty
open import Syntax.Lin.Obj
open import Signature.Arith using (isFloat)

-- The base linear types are the types themselves.
TanSig : Scalar → Ty → LObj Ty
TanSig s t = if isFloat s then ⌈ t ⌉ else 𝟘

Tan : Ty → LObj Ty
Tan (scalar s)   = TanSig s (scalar s)
Tan (tensor P s) = TanSig s (tensor P s)

TanO : Obj → LObj Ty
TanO 𝟙       = 𝟘
TanO (‵ t)   = Tan t
TanO (A × B) = TanO A ⊕ TanO B
