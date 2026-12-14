{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Objects and signatures of the linear fibre language (Syntax.Lin).
--
-- The linear fibre over a primal object A is a category with finite
-- biproducts whose objects are LObj: the tangent (or cotangent) types.
-- `Base` is the set of base linear types (for AD: the float types, so
-- that integers have the zero object as tangent); a primitive's linear
-- part is a generator of Λ, indexed by the primal object P it reads.
------------------------------------------------------------------------

module Syntax.Lin.Obj where

open import Syntax.Ty using (Obj)

infixr 7 _⊕_
data LObj (Base : Set) : Set where
  𝟘   : LObj Base
  ⌈_⌉ : Base → LObj Base
  _⊕_ : LObj Base → LObj Base → LObj Base

-- A linear signature: base linear types and linear generators.  The
-- generator `l : Λ P X Y` is a linear map X ⊸ Y that may read a primal
-- value of type P (scaling by cos x reads x).
record LinSig : Set₁ where
  field
    Base : Set
    Λ    : Obj → LObj Base → LObj Base → Set
