{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Float as a *raw* semiring: operations only, no laws.  Used solely as
-- a test oracle for the reference semantics.  No proof may assume
-- laws about it.
------------------------------------------------------------------------

module Semantics.Float where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Float.Base as F using (Float)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

Float-rawSemiring : RawSemiring 0ℓ 0ℓ
Float-rawSemiring = record
  { Carrier = Float
  ; _≈_     = _≡_
  ; _+_     = F._+_
  ; _*_     = F._*_
  ; 0#      = 0.0
  ; 1#      = 1.0
  }
