{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Real-number operations beyond the semiring, at float types only:
-- subtraction, division, maximum and exp (what softmax needs), and the
-- comparison ge x y = 1 if x ≥ y, else 0 (what argmax needs; an
-- indicator, so bodies stay in one scalar type).
--
-- A model supplies them as `RealOps R`, lawless like the raw
-- semirings: the oracle uses IEEE Float.  Laws (an ordered field, exp a
-- homomorphism + → ·) are assumptions of the theorems that need them,
-- never of the definitions.
--
-- Body = Arith ⊕ Real is the signature of scalar bodies of generics.
--
-- Elementary functions (Box–Muller sampling, NN.Random), float only:
--
--   sqrt sin cos s : s → s   (math.sqrt, math.sin, math.cos)
--
-- supplied by a model as √, sine, cosine (unconstrained for √ at < 0).
--
-- Integer bit operations (for pseudo-random numbers, NN.Random), at
-- the word types i32 and i64 only:
--
--   xori shrui shli remui s : s × s → s   (arith.xori, shrui, shli, remui)
--   uitofp s t              : s → t       (arith.uitofp, unsigned int → float)
--
-- Integer scalars are abstract semirings in the semantics, where xor
-- and shifts cannot be defined: a model supplies them as `BitOps`, a
-- field of RealOps, with no laws at all (the oracle: wrap-around on
-- 32/64 bits, Semantics.Float).  They have derivative 0 (AD.Body.Semantics).
--
-- For the same reason an integer value cannot be read as a position:
-- BitOps.clampᵇ s n x is the position of [0, n] that the integer x
-- stands for, used by the data-dependent gather (Signature.Iota); the
-- oracle and the emitted code clamp, min (unsigned x, n).
------------------------------------------------------------------------

module Signature.Real where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Bool.Base using (_∧_) renaming (T to True)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String; _++_)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Syntax.Sig using (Sig; _⊕_)
open import Signature.Arith as Arith using (Arith; S; isFloat; isWord; printArith)

data Real : Sig where
  sub div max ge : (s : Scalar) → .{True (isFloat s)} → Real (S s × S s) (S s)
  exp log     : (s : Scalar) → .{True (isFloat s)} → Real (S s) (S s)
  sqrt sin cos : (s : Scalar) → .{True (isFloat s)} → Real (S s) (S s)
  tanh log1p expm1 absf erf floor ceil : (s : Scalar) → .{True (isFloat s)} → Real (S s) (S s)
  powf atan2 : (s : Scalar) → .{True (isFloat s)} → Real (S s × S s) (S s)
  xori shrui shli remui : (s : Scalar) → .{True (isWord s)} → Real (S s × S s) (S s)
  uitofp      : (s t : Scalar) → .{True (isWord s ∧ isFloat t)} → Real (S s) (S t)
  -- select (c , x , y): x where c ≠ 0, y where c = 0 (c is usually the
  -- 0/1 of ge)
  select      : (s : Scalar) → .{True (isFloat s)} → Real (S s × (S s × S s)) (S s)

-- Scalar bodies.
Body : Sig
Body = Arith ⊕ Real

------------------------------------------------------------------------
-- Models

-- Bit operations on the word types, lawless.  Shifts by at least the
-- width and remainder by 0 are poison/undefined in MLIR: a model may
-- give them any value.  clampᵇ reads an integer as a position of
-- [0, n] (out of range: what the model says; emitted code clamps).
record BitOps {c ℓ} (R : Scalar → RawSemiring c ℓ) : Set c where
  private
    Car : Scalar → Set c
    Car s = RawSemiring.Carrier (R s)
  field
    xorᵇ shrᵇ shlᵇ remᵇ : ∀ s → Car s → Car s → Car s
    uitofpᵇ             : ∀ s t → Car s → Car t
    clampᵇ              : ∀ s n → Car s → Fin (suc n)

record RealOps {c ℓ} (R : Scalar → RawSemiring c ℓ) : Set c where
  private
    Car : Scalar → Set c
    Car s = RawSemiring.Carrier (R s)
  field
    _−_ _÷_ _⊔_ : ∀ s → Car s → Car s → Car s
    _≥ᶜ_        : ∀ s → Car s → Car s → Car s   -- 1 or 0
    selectᶜ     : ∀ s → Car s → Car s → Car s → Car s   -- second if first ≠ 0
    e^          : ∀ s → Car s → Car s
    ln          : ∀ s → Car s → Car s   -- natural log (unconstrained at ≤ 0)
    -∞          : ∀ s → Car s          -- the unit of max
    √           : ∀ s → Car s → Car s   -- square root (unconstrained at < 0)
    sine cosine : ∀ s → Car s → Car s
    tanhᶜ log1pᶜ expm1ᶜ absᶜ erfᶜ floorᶜ ceilᶜ : ∀ s → Car s → Car s
    powᶜ atan2ᶜ : ∀ s → Car s → Car s → Car s
    bits        : BitOps R             -- integer bit operations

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
  ⟦ inj₂ (ge s)   ⟧ᴳ (x , y) = _≥ᶜ_ s x y
  ⟦ inj₂ (exp s)  ⟧ᴳ x       = e^ s x
  ⟦ inj₂ (log s)  ⟧ᴳ x       = ln s x
  ⟦ inj₂ (sqrt s) ⟧ᴳ x       = √ s x
  ⟦ inj₂ (sin s)  ⟧ᴳ x       = sine s x
  ⟦ inj₂ (cos s)  ⟧ᴳ x       = cosine s x
  ⟦ inj₂ (tanh s)  ⟧ᴳ x      = tanhᶜ s x
  ⟦ inj₂ (log1p s) ⟧ᴳ x      = log1pᶜ s x
  ⟦ inj₂ (expm1 s) ⟧ᴳ x      = expm1ᶜ s x
  ⟦ inj₂ (absf s)  ⟧ᴳ x      = absᶜ s x
  ⟦ inj₂ (erf s)   ⟧ᴳ x      = erfᶜ s x
  ⟦ inj₂ (floor s) ⟧ᴳ x      = floorᶜ s x
  ⟦ inj₂ (ceil s)  ⟧ᴳ x      = ceilᶜ s x
  ⟦ inj₂ (powf s)  ⟧ᴳ (x , y) = powᶜ s x y
  ⟦ inj₂ (atan2 s) ⟧ᴳ (x , y) = atan2ᶜ s x y
  ⟦ inj₂ (xori s)  ⟧ᴳ (x , y) = BitOps.xorᵇ bits s x y
  ⟦ inj₂ (shrui s) ⟧ᴳ (x , y) = BitOps.shrᵇ bits s x y
  ⟦ inj₂ (shli s)  ⟧ᴳ (x , y) = BitOps.shlᵇ bits s x y
  ⟦ inj₂ (remui s) ⟧ᴳ (x , y) = BitOps.remᵇ bits s x y
  ⟦ inj₂ (uitofp s t) ⟧ᴳ x    = BitOps.uitofpᵇ bits s t x
  ⟦ inj₂ (select s) ⟧ᴳ (c , (x , y)) = selectᶜ s c x y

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
printReal (ge s)  (‵ x , ‵ y) (‵ r) =
  -- uge: true when unordered too, as the oracle's  not (x < y).
  (r ++ "_c = arith.cmpf uge, " ++ x ++ ", " ++ y ++ " : " ++ showScalar s)
  ∷ (r ++ " = arith.uitofp " ++ r ++ "_c : i1 to " ++ showScalar s) ∷ []
printReal (exp s) (‵ x)       (‵ r) = (r ++ " = math.exp " ++ x ++ " : " ++ showScalar s) ∷ []
printReal (log s) (‵ x)       (‵ r) = (r ++ " = math.log " ++ x ++ " : " ++ showScalar s) ∷ []
printReal (sqrt s) (‵ x)      (‵ r) = (r ++ " = math.sqrt " ++ x ++ " : " ++ showScalar s) ∷ []
printReal (sin s) (‵ x)       (‵ r) = (r ++ " = math.sin " ++ x ++ " : " ++ showScalar s) ∷ []
printReal (cos s) (‵ x)       (‵ r) = (r ++ " = math.cos " ++ x ++ " : " ++ showScalar s) ∷ []
printReal (tanh s) (‵ x)      (‵ r) = (r ++ " = math.tanh " ++ x ++ " : " ++ showScalar s) ∷ []
printReal (log1p s) (‵ x)     (‵ r) = (r ++ " = math.log1p " ++ x ++ " : " ++ showScalar s) ∷ []
printReal (expm1 s) (‵ x)     (‵ r) = (r ++ " = math.expm1 " ++ x ++ " : " ++ showScalar s) ∷ []
printReal (absf s) (‵ x)      (‵ r) = (r ++ " = math.absf " ++ x ++ " : " ++ showScalar s) ∷ []
printReal (erf s) (‵ x)       (‵ r) = (r ++ " = math.erf " ++ x ++ " : " ++ showScalar s) ∷ []
printReal (floor s) (‵ x)     (‵ r) = (r ++ " = math.floor " ++ x ++ " : " ++ showScalar s) ∷ []
printReal (ceil s) (‵ x)      (‵ r) = (r ++ " = math.ceil " ++ x ++ " : " ++ showScalar s) ∷ []
printReal (powf s) (‵ x , ‵ y) (‵ r) = (r ++ " = math.powf " ++ x ++ ", " ++ y ++ " : " ++ showScalar s) ∷ []
printReal (atan2 s) (‵ x , ‵ y) (‵ r) = (r ++ " = math.atan2 " ++ x ++ ", " ++ y ++ " : " ++ showScalar s) ∷ []
printReal (xori s)  (‵ x , ‵ y) (‵ r) = bin "xori" s r x y ∷ []
printReal (shrui s) (‵ x , ‵ y) (‵ r) = bin "shrui" s r x y ∷ []
printReal (shli s)  (‵ x , ‵ y) (‵ r) = bin "shli" s r x y ∷ []
printReal (remui s) (‵ x , ‵ y) (‵ r) = bin "remui" s r x y ∷ []
printReal (uitofp s t) (‵ x)    (‵ r) =
  (r ++ " = arith.uitofp " ++ x ++ " : " ++ showScalar s ++ " to " ++ showScalar t) ∷ []
printReal (select s) (‵ c , (‵ x , ‵ y)) (‵ r) =
  -- une: a NaN condition counts as nonzero, as the oracle's  not (c == 0).
  (r ++ "_z = arith.constant 0.0 : " ++ showScalar s)
  ∷ (r ++ "_c = arith.cmpf une, " ++ c ++ ", " ++ r ++ "_z : " ++ showScalar s)
  ∷ (r ++ " = arith.select " ++ r ++ "_c, " ++ x ++ ", " ++ y ++ " : " ++ showScalar s) ∷ []

printBody : PrintGen Body
printBody = printArith ⊕ᴱ printReal

-- The MLIR spelling of -∞ (the unit of a max reduction).
negInf : Scalar → String
negInf f64 = "0xFFF0000000000000"
negInf _   = "0xFF800000"
