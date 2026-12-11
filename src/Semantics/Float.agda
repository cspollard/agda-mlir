{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The test oracle: Float as a *raw* semiring (operations only, no
-- laws) for the float types; for the integer types the rings ℤ/2^b
-- (reducing after every operation, exactly the machine's wrap-around
-- semantics, and keeping values bounded), with GF(2) = (Bool, xor, ∧)
-- for i1.  No proof may assume laws about the Float part.
------------------------------------------------------------------------

module Semantics.Float where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Float.Base as F using (Float)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Nat.Base as ℕ using (ℕ; _^_; NonZero; >-nonZero)
open import Data.Nat.Properties using (m^n>0)
open import Data.Bool.Properties using (xor-∧-commutativeRing)

open import Syntax.Ty using (Scalar; i1; i32; i64; index; f32; f64)

Float-rawSemiring : RawSemiring 0ℓ 0ℓ
Float-rawSemiring = record
  { Carrier = Float
  ; _≈_     = _≡_
  ; _+_     = F._+_
  ; _*_     = F._*_
  ; 0#      = 0.0
  ; 1#      = 1.0
  }

-- GF(2): i1 with xor and ∧ (matching arith.addi / arith.muli on i1).
GF2-rawSemiring : RawSemiring 0ℓ 0ℓ
GF2-rawSemiring =
  CommutativeSemiring.rawSemiring (CommutativeRing.commutativeSemiring xor-∧-commutativeRing)

-- ℤ/2^b, represented by ℕ in [0, 2^b).
Mod-rawSemiring : ℕ → RawSemiring 0ℓ 0ℓ
Mod-rawSemiring b = record
  { Carrier = ℕ
  ; _≈_     = _≡_
  ; _+_     = λ x y → red (x ℕ.+ y)
  ; _*_     = λ x y → red (x ℕ.* y)
  ; 0#      = 0
  ; 1#      = red 1
  }
  where
    instance _ : NonZero (2 ^ b)
             _ = >-nonZero (m^n>0 2 b)
    red : ℕ → ℕ
    red x = x ℕ.% (2 ^ b)

oracle : Scalar → RawSemiring 0ℓ 0ℓ
oracle i1    = GF2-rawSemiring
oracle i32   = Mod-rawSemiring 32
oracle i64   = Mod-rawSemiring 64
oracle index = Mod-rawSemiring 64
oracle f32   = Float-rawSemiring
oracle f64   = Float-rawSemiring

------------------------------------------------------------------------
-- The real-number operations at float types (IEEE, via Float).  At the
-- integer types no generator uses them; they are filled with
-- placeholders.

open import Data.Bool.Base using (if_then_else_)
open import Signature.Real using (RealOps)

private
  Car : Scalar → Set
  Car s = RawSemiring.Carrier (oracle s)

  lift₂ : (Float → Float → Float) → ∀ s → Car s → Car s → Car s
  lift₂ f f32 = f
  lift₂ f f64 = f
  lift₂ f _   = λ x _ → x

  lift₁ : (Float → Float) → ∀ s → Car s → Car s
  lift₁ f f32 = f
  lift₁ f f64 = f
  lift₁ f _   = λ x → x

  negInf : ∀ s → Car s
  negInf f32 = F.- (1.0 F.÷ 0.0)
  negInf f64 = F.- (1.0 F.÷ 0.0)
  negInf s   = RawSemiring.0# (oracle s)

oracleOps : RealOps oracle
oracleOps = record
  { _−_ = lift₂ F._-_
  ; _÷_ = lift₂ F._÷_
  ; _⊔_ = lift₂ (λ x y → if x F.<ᵇ y then y else x)
  ; e^  = lift₁ F.e^_
  ; -∞  = negInf
  }
