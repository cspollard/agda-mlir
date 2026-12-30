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
--
-- The activation functions of UAT.md, phase 7, step 10 (each proved equal
-- to its abstract counterpart of UAT.Act.* in a lawful model by
-- UAT.Link.Activations): tanh, logistic, hardSigmoid, leakyReLU, silu,
-- elu, softplus, and the helpers neg, min and abs.  There is no min or
-- negation generator: min x y = − max (− x) (− y) and − x = 0 − x.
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
open import Data.Nat.Base using (ℕ)

module _ (s : Scalar) .(fl : True (isFloat s)) where
  open Su.Float s fl using (exp; log; _-_; _/_)

  -- tanh x = 1 − 2 / (exp (2x) + 1).  Exact at ±∞ (exp overflows to ∞ and
  -- 2/∞ = 0, or underflows to 0 and the result is −1), where
  -- (eˣ − e⁻ˣ)/(eˣ + e⁻ˣ) gives ∞/∞ = NaN.
  tanh : ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s)
  tanh x = lit 1 - lit 2 / (exp (lit 2 * x) + lit 1)

  -- Helpers: − x = 0 − x, min x y = − max (− x) (− y), ∣ x ∣ = max x (− x).
  neg : ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s)
  neg x = lit 0 - x

  min : ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s) → B.Tm Γ (S s)
  min x y = neg (Su.max {fl = fl} (neg x) (neg y))

  abs : ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s)
  abs x = Su.max {fl = fl} x (neg x)

  -- The logistic function 1 / (1 + exp (− x)).  Stable at both ends:
  -- exp (− x) overflows to ∞ for very negative x and 1/∞ = 0, and
  -- underflows to 0 for large x, giving 1.
  logistic : ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s)
  logistic x = lit 1 / (lit 1 + exp (neg x))

  -- The clamp to [0, 1], (x ∨ 0) ∧ 1.
  hardSigmoid : ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s)
  hardSigmoid x = min (Su.max {fl = fl} x (lit 0)) (lit 1)

  -- Leaky ReLU with slope p / q (0 ≤ p / q < 1): (p / q) x ∨ x.
  leakyReLU : ℕ → ℕ → ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s)
  leakyReLU p q x = Su.max {fl = fl} ((lit p / lit q) * x) x

  -- SiLU x · logistic x.
  silu : ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s)
  silu x = x * logistic x

  -- ELU: x ∨ 0 + α (exp (x ∧ 0) − 1), α = p / q.  The exponential is
  -- only taken at arguments ≤ 0, so it does not overflow.
  elu : ℕ → ℕ → ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s)
  elu p q x = Su.max {fl = fl} x (lit 0) + (lit p / lit q) * (exp (min x (lit 0)) - lit 1)

  -- softplus x = log (1 + exp x) = (x ∨ 0) + log (1 + exp (− ∣ x ∣)):
  -- the argument of exp is ≤ 0, so no overflow (log (1 + exp x) is ∞ for
  -- x ≳ 88 at f32).
  softplus : ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s)
  softplus x = Su.max {fl = fl} x (lit 0) + log (lit 1 + exp (neg (abs x)))

  -- GELU: 0.5 · x · (1 + erf (x / √2)), using math.erf.
  gelu : ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s)
  gelu x = (lit 1 / lit 2) * x * (lit 1 + Su.Float.erf s fl (x / Su.Float.sqrt s fl (lit 2)))

  -- Numerically accurate softplus and ELU using math.log1p and math.expm1.
  softplusAccurate : ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s)
  softplusAccurate x = Su.max {fl = fl} x (lit 0) + Su.Float.log1p s fl (exp (neg (Su.Float.absf s fl x)))

  eluAccurate : ℕ → ℕ → ∀ {Γ} → B.Tm Γ (S s) → B.Tm Γ (S s)
  eluAccurate p q x = Su.max {fl = fl} x (lit 0) + (lit p / lit q) * Su.Float.expm1 s fl (min x (lit 0))
