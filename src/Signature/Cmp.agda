{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Comparisons and casts: the scalar generators control flow needs
-- (an i1 for scf.if / scf.while, and loop indices as data).
--
--   lt s     : s × s → i1     (arith.cmpi slt / arith.cmpf olt)
--   cast s t : s → t          (index_cast, ext/trunc, int↔float)
--
-- An i1 is a bit, 0 or 1: it widens without its sign (extui,
-- index_castui, uitofp).  A float casts to i1 as its truncation
-- modulo 2, through i64, since fptosi to a signed i1 holds only -1
-- and 0.
--
-- Like RealOps, a model supplies them lawlessly (CmpOps), together
-- with how to read an i1 as a Bool (needed to branch).
------------------------------------------------------------------------

module Signature.Cmp where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Bool.Base using (Bool; true; false; if_then_else_) renaming (T to True)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String; _++_)

open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Signature.Arith using (S; isFloat)
open import Codegen.Emit using (PrintGen; showScalar)

------------------------------------------------------------------------
-- Which casts exist, and the MLIR op for each.

private
  width : Scalar → Maybe String
  width i1  = just "1"
  width i32 = just "32"
  width i64 = just "64"
  width _   = nothing

  wider : Scalar → Scalar → Bool
  wider i64 i32 = true
  wider i64 i1  = true
  wider i32 i1  = true
  wider _   _   = false

  isInt : Scalar → Bool
  isInt s = is-just (width s)

castOp : Scalar → Scalar → Maybe String
castOp index t     = if isInt t then just "arith.index_cast" else nothing
castOp i1    index = just "arith.index_castui"
castOp s     index = if isInt s then just "arith.index_cast" else nothing
castOp f32   f64   = just "arith.extf"
castOp f64   f32   = just "arith.truncf"
castOp s     t     =
  if isInt s ∧′ isInt t then
    (if wider t s then just (if isI1 s then "arith.extui" else "arith.extsi")
     else if wider s t then just "arith.trunci" else nothing)
  else if isInt s ∧′ isFloat t then just (if isI1 s then "arith.uitofp" else "arith.sitofp")
  else if isFloat s ∧′ isInt t then just "arith.fptosi"
  else nothing
  where
    _∧′_ : Bool → Bool → Bool
    true  ∧′ b = b
    false ∧′ _ = false
    isI1 : Scalar → Bool
    isI1 i1 = true
    isI1 _  = false

castable : Scalar → Scalar → Bool
castable s t = is-just (castOp s t)

data Cmp : Sig where
  lt   : (s : Scalar) → Cmp (S s × S s) (S i1)
  cast : (s t : Scalar) → .{True (castable s t)} → Cmp (S s) (S t)

------------------------------------------------------------------------
-- Reference semantics

record CmpOps {c ℓ} (R : Scalar → RawSemiring c ℓ) : Set c where
  private
    Car : Scalar → Set c
    Car s = RawSemiring.Carrier (R s)
  field
    _<ᶜ_  : ∀ s → Car s → Car s → Car i1
    castᶜ : ∀ s t → Car s → Car t
    isTrue : Car i1 → Bool          -- reading a condition

module Reference {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : CmpOps R) where
  open import Semantics.Reference R using (RefCC; ⟦_⟧ᵀ)
  open import Syntax.Free.Universal Cmp RefCC ⟦_⟧ᵀ public
    using (Gens; ⟦_⟧ₒ; module Interpret)
  open CmpOps ops

  ⟦_⟧ᴳ : Gens
  ⟦ lt s       ⟧ᴳ (x , y) = _<ᶜ_ s x y
  ⟦ cast s t   ⟧ᴳ x       = castᶜ s t x

  open Interpret ⟦_⟧ᴳ public

------------------------------------------------------------------------
-- MLIR

printCmp : PrintGen Cmp
printCmp (lt s) (‵ x , ‵ y) (‵ r) =
  (r ++ " = " ++ (if isFloat s then "arith.cmpf olt, " else "arith.cmpi slt, ")
     ++ x ++ ", " ++ y ++ " : " ++ showScalar s) ∷ []
printCmp (cast s t) (‵ x) (‵ r) = line (isFloat s) t (castOp s t)
  where
    op₁ : String → String → String → String → String → String
    op₁ o v a from to = v ++ " = " ++ o ++ " " ++ a ++ " : " ++ from ++ " to " ++ to
    line : Bool → Scalar → Maybe String → List String
    line true i1 (just o) =
      op₁ o (r ++ "_i64") x (showScalar s) "i64" ∷ op₁ "arith.trunci" r (r ++ "_i64") "i64" "i1" ∷ []
    line _    _  (just o) = op₁ o r x (showScalar s) (showScalar t) ∷ []
    line _    _  nothing  = []
