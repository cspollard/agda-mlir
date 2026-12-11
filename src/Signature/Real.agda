{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Real-number operations beyond the semiring, at float types only:
-- subtraction, division, maximum and exp (what softmax needs).
--
-- A model supplies them as `RealOps R`, lawless like the raw
-- semirings: the oracle uses IEEE Float.  Laws (an ordered field, exp a
-- homomorphism + → ·) are assumptions of the theorems that need them,
-- never of the definitions.
--
-- Body = Arith ⊕ Real is the signature of scalar bodies of generics.
------------------------------------------------------------------------

module Signature.Real where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String; _++_)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Syntax.Sig using (Sig; _⊕_)
open import Signature.Arith as Arith using (Arith; S; isFloat; printArith)

data Real : Sig where
  sub div max : (s : Scalar) → .{True (isFloat s)} → Real (S s × S s) (S s)
  exp         : (s : Scalar) → .{True (isFloat s)} → Real (S s) (S s)

-- Evidence that a scalar type is a float type, found by instance
-- search (also from a local ⦃ IsFloat s ⦄ in generic code).
data IsFloat : Scalar → Set where
  instance f32ᶠ : IsFloat f32
           f64ᶠ : IsFloat f64

isFloat-true : ∀ {s} → IsFloat s → True (isFloat s)
isFloat-true f32ᶠ = _
isFloat-true f64ᶠ = _

-- Scalar bodies.
Body : Sig
Body = Arith ⊕ Real

------------------------------------------------------------------------
-- Models

record RealOps {c ℓ} (R : Scalar → RawSemiring c ℓ) : Set c where
  private
    Car : Scalar → Set c
    Car s = RawSemiring.Carrier (R s)
  field
    _−_ _÷_ _⊔_ : ∀ s → Car s → Car s → Car s
    e^          : ∀ s → Car s → Car s
    -∞          : ∀ s → Car s          -- the unit of max

module Reference {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R) where
  open import Semantics.Reference R using (RefCC; ⟦_⟧ᵀ)
  open import Syntax.Free.Universal Body RefCC ⟦_⟧ᵀ public
    using (Gens; ⟦_⟧ₒ; module Interpret)
  open RealOps ops
  module Ar = Arith.Reference R

  ⟦_⟧ᴳ : Gens
  ⟦ inj₁ a        ⟧ᴳ x       = Ar.⟦ a ⟧ᴳ x
  ⟦ inj₂ (sub s)  ⟧ᴳ (x , y) = _−_ s x y
  ⟦ inj₂ (div s)  ⟧ᴳ (x , y) = _÷_ s x y
  ⟦ inj₂ (max s)  ⟧ᴳ (x , y) = _⊔_ s x y
  ⟦ inj₂ (exp s)  ⟧ᴳ x       = e^ s x

  open Interpret ⟦_⟧ᴳ public

------------------------------------------------------------------------
-- MLIR

open import Codegen.Emit using (PrintGen; showScalar; _⊕ᴱ_)

private
  bin : String → Scalar → String → String → String → String
  bin o s r x y = r ++ " = arith." ++ o ++ " " ++ x ++ ", " ++ y ++ " : " ++ showScalar s

printReal : PrintGen Real
printReal (sub s) (‵ x , ‵ y) (‵ r) = bin "subf" s r x y ∷ []
printReal (div s) (‵ x , ‵ y) (‵ r) = bin "divf" s r x y ∷ []
printReal (max s) (‵ x , ‵ y) (‵ r) = bin "maximumf" s r x y ∷ []
printReal (exp s) (‵ x)       (‵ r) = (r ++ " = math.exp " ++ x ++ " : " ++ showScalar s) ∷ []

printBody : PrintGen Body
printBody = printArith ⊕ᴱ printReal

-- The MLIR spelling of -∞ (the unit of a max reduction).
negInf : Scalar → String
negInf f64 = "0xFFF0000000000000"
negInf _   = "0xFF800000"
