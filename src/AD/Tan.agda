{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Tangent types for AD (ADPlan.md): the linear object over each
-- object of the free cartesian category.  A float scalar or float
-- tensor has itself as tangent; an integer or boolean type has the
-- zero object (no tangent), so integer index arithmetic carries no
-- tangent code; products go to ⊕ and the terminal object to 𝟘.
------------------------------------------------------------------------

module AD.Tan where

open import Data.Bool.Base using () renaming (T to True)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Syntax.Ty
open import Syntax.Lin.Obj
open import Signature.Arith using (isFloat)

-- The base linear types are the types themselves.  Defined by cases on
-- the scalar type, so that it reduces on every closed type and can be
-- matched on; generic code uses `TanSig-float`.
TanSig : Scalar → Ty → LObj Ty
TanSig i1    t = 𝟘
TanSig i32   t = 𝟘
TanSig i64   t = 𝟘
TanSig index t = 𝟘
TanSig f32   t = ⌈ t ⌉
TanSig f64   t = ⌈ t ⌉

-- For a generic scalar type, the evidence `True (isFloat s)` (a
-- generator's irrelevant side condition) gives the float tangent.
TanSig-float : ∀ s t → .(True (isFloat s)) → TanSig s t ≡ ⌈ t ⌉
TanSig-float i1    t ()
TanSig-float i32   t ()
TanSig-float i64   t ()
TanSig-float index t ()
TanSig-float f32   t _ = refl
TanSig-float f64   t _ = refl

Tan : Ty → LObj Ty
Tan (scalar s)   = TanSig s (scalar s)
Tan (tensor P s) = TanSig s (tensor P s)

TanO : Obj → LObj Ty
TanO = TanObj Tan
