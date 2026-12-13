{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Scalar arithmetic at every scalar type: addition, multiplication and
-- literals (the semiring operations).  Reference semantics over one
-- raw semiring per scalar type; MLIR via the `arith` dialect
-- (addf/mulf for floats, addi/muli for integers, index and i1).
------------------------------------------------------------------------

module Signature.Arith where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (_∷_; [])
open import Data.Nat.Base using (ℕ; _%_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String; _++_)

open import Syntax.Ty
open import Syntax.Sig using (Sig)

-- The object of one scalar.
S : Scalar → Obj
S s = ‵ scalar s

F32 : Obj
F32 = S f32

data Arith : Sig where
  add mul : (s : Scalar) → Arith (S s × S s) (S s)
  const   : (s : Scalar) → ℕ → Arith 𝟙 (S s)

pattern addf     = add f32
pattern mulf     = mul f32
pattern constf n = const f32 n

------------------------------------------------------------------------
-- Reference semantics of the generators, over raw semirings.

module Reference {c ℓ} (R : Scalar → RawSemiring c ℓ) where
  import Codegen.Correct
  open import Semantics.Reference R using (RefCC; ⟦_⟧ᵀ; fromℕ; module R)
  open import Syntax.Free.Universal Arith RefCC ⟦_⟧ᵀ public
    using (Gens; ⟦_⟧ₒ; module Interpret)

  ⟦_⟧ᴳ : Gens
  ⟦ add s     ⟧ᴳ (x , y) = R._+_ s x y
  ⟦ mul s     ⟧ᴳ (x , y) = R._*_ s x y
  ⟦ const s n ⟧ᴳ _       = fromℕ s n

  -- ⟦_⟧, ⟦⟧-resp-≈, ⟦_⟧F (the functor), ⟦⟧-isCartesian, ⟦⟧-unique, …
  open Interpret ⟦_⟧ᴳ public

  -- Code generation is correct for this semantics: for every program
  -- f and input x,  toS (Sem (emit f) (fromS A x)) ≡ ⟦ f ⟧ x.
  open import Codegen.Correct Arith ⟦_⟧ᵀ public using (toS; fromS)
  open Codegen.Correct.Correct Arith ⟦_⟧ᵀ ⟦_⟧ᴳ public using (Sem; correct; correct′)

------------------------------------------------------------------------
-- MLIR printing of the generators.

open import Codegen.Emit using (PrintGen; showScalar)

isFloat : Scalar → Bool
isFloat f32 = true
isFloat f64 = true
isFloat _   = false

-- The machine-word integer types (bit operations: Signature.Real).
isWord : Scalar → Bool
isWord i32 = true
isWord i64 = true
isWord _   = false

-- MLIR spelling of the literal n at scalar type s.
literal : Scalar → ℕ → String
literal i1 n = show (n % 2)
literal s  n = if isFloat s then show n ++ ".0" else show n

private
  suffix : Scalar → String
  suffix s = if isFloat s then "f" else "i"

  binop : String → Scalar → String → String → String → String
  binop o s r x y = r ++ " = arith." ++ o ++ suffix s ++ " " ++ x ++ ", " ++ y ++ " : " ++ showScalar s

printArith : PrintGen Arith
printArith (add s)     (‵ x , ‵ y) (‵ r) = binop "add" s r x y ∷ []
printArith (mul s)     (‵ x , ‵ y) (‵ r) = binop "mul" s r x y ∷ []
printArith (const s n) _           (‵ r) =
  (r ++ " = arith.constant " ++ literal s n ++ " : " ++ showScalar s) ∷ []
