{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Derived scalar functions: composites of existing generators.
--
-- Nothing here touches the signature, the semantics or AD: differentiation,
-- proofs and emission come from the parts.  Use these when a function is
-- definable from existing operations (docs/STYLE.md); add a generator only
-- when it is not, or as a shortcut (ADPlan.md §2a, route C).
--
-- Each function is stated for a float scalar type s, with the evidence
-- (irrelevant) as a module parameter, as in NN.Loss.  Formulas are chosen
-- to be stable at the extremes.
------------------------------------------------------------------------

module Surface.Derived where

open import Data.Bool.Base using () renaming (T to True)

open import Syntax.Ty
open import Signature.Arith using (S; isFloat)
open import Signature.Real using (Body)
import Syntax.Term
module B = Syntax.Term Body
import Surface.Linalg as Su
open Su using (lit; _+_; _*_)

module _ (s : Scalar) .(fl : True (isFloat s)) where
  open Su.Float s fl using (exp; _-_; _/_)

  -- tanh x = 1 − 2 / (exp (2x) + 1).  Exact at ±∞ (exp overflows to ∞ and
  -- 2/∞ = 0, or underflows to 0 and the result is −1), where
  -- (eˣ − e⁻ˣ)/(eˣ + e⁻ˣ) gives ∞/∞ = NaN.
  tanh : ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s)
  tanh x = lit 1 - lit 2 / (exp (lit 2 * x) + lit 1)
