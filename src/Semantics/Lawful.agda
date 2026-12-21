{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Lawful models of the real operations at a scalar type.
--
-- The reference semantics takes a semiring per scalar and total
-- operations − ÷ ⊔ e^ (Signature.Real.RealOps), as floats have.  At a
-- float scalar s, a model is lawful when
--
--   * its semiring is (the semiring of) an ordered Heyting field,
--   * e^ is an exponential for it, and ln its inverse on positives,
--   * 1 + x ≤ e^x (which makes e^ the exponential: with e^(x+y) =
--     e^x·e^y it forces e^'(0) = 1; the axioms of IsExp alone also
--     admit a^x for any a > 1),
--   * x − y ≈ x + (− y),
--   * ÷ divides: (x ÷ y) · y ≈ x whenever y # 0, and
--   * away from ties, x ⊔ y is the larger and [x ≥ y] is 1 or 0;
--   * √ is nonnegative and squares to its argument on 0 ≤ x (the
--     fields √-nonneg and √-square of agda-reals' IsSqrt, which also
--     asks for a lattice this record does not have; 0 < x → 0 < √ x
--     follows, as 0<√ below);
--
-- and its max-reductions are lawful (LawfulMax) when ⊔ with −∞ is a
-- bounded join-semilattice.
--
-- Total division is unconstrained at y ≈ 0, as for floats; ⊔ and
-- [x ≥ y] are unconstrained at ties.  Rewrites
-- proven against a lawful model hold for any such model, e.g. the
-- reals; for floats they hold up to rounding.  The structures are
-- agda-reals' abstract ones (Data.Real.Abstract, the lib/agda-reals
-- submodule), with one level for both # and <.  Where emitted float
-- code deviates from these laws is listed in PLAN.md §1.8.
------------------------------------------------------------------------

module Semantics.Lawful where

open import Relation.Nullary.Negation.Core using (¬_)

open import Algebra.Bundles using (Semiring)
open import Algebra.Core using (Op₁; Op₂)
open import Level using (_⊔_; suc)
open import Relation.Binary.Core using (Rel)

open import Syntax.Ty using (Scalar)
open import Data.Bool.Base using () renaming (T to True)
open import Signature.Arith using (isFloat)
open import Signature.Real using (RealOps)
open import Algebra.Structures using (IsIdempotentCommutativeMonoid)
open import Algebra.Bundles using (Monoid)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
open import Data.Real.Abstract.Exp.Structures using (IsExp; IsLog)
open import Data.Real.Abstract.Exp.Bundles using (OrderedHeytingFieldWithExp)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Archimedean using (IsArchimedean)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

record LawfulReal {c ℓ} (Rs : Scalar → Semiring c ℓ)
                  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
                  (s : Scalar) ℓ₂ : Set (c ⊔ ℓ ⊔ suc ℓ₂) where
  open Semiring (Rs s)
  private module O = RealOps ops
  infix 4 _#_ _<_
  infix 8 -_
  field
    -- s is a float type: the tangent of an integer type is zero
    -- (AD.Tan), and the forward derivative T of AD.Body.Semantics is
    -- the literal 0 there.
    isFloatˢ : True (isFloat s)
    _#_ _<_ : Rel Carrier ℓ₂
    -_      : Op₁ Carrier
    isOrderedHeytingField : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_
    -- e^ an exponential, ln its inverse on positives (total: like ÷,
    -- unconstrained elsewhere, so it ignores the positivity proof)
    isLog   : IsLog isOrderedHeytingField (O.e^ s) (λ x _ → O.ln s x)
    −-def   : ∀ x y → O._−_ s x y ≈ x + - y
    ÷-def   : ∀ x {y} → y # 0# → O._÷_ s x y * y ≈ x
    -- 1 + x ≤ e^x: with exp-+ this pins e^ down to the exponential
    -- (its derivative at 0 is 1), excluding e.g. 2^x.  (≤ is ¬ >.)
    exp-≥1+ : ∀ x → ¬ (O.e^ s x < 1# + x)
    -- max and the indicator [x ≥ y] away from ties.
    ⊔-<     : ∀ {x y} → x < y → O._⊔_ s x y ≈ y
    ⊔->     : ∀ {x y} → y < x → O._⊔_ s x y ≈ x
    ≥ᶜ-<    : ∀ {x y} → x < y → O._≥ᶜ_ s x y ≈ 0#
    ≥ᶜ->    : ∀ {x y} → y < x → O._≥ᶜ_ s x y ≈ 1#
    -- select, on either side of zero and at it.
    select-< : ∀ {c x y} → c < 0# → O.selectᶜ s c x y ≈ x
    select-> : ∀ {c x y} → 0# < c → O.selectᶜ s c x y ≈ x
    select-0 : ∀ {c x y} → c ≈ 0# → O.selectᶜ s c x y ≈ y
    -- √: IsSqrt's √-nonneg and √-square (0 ≤ x is ¬ x < 0).  Nothing
    -- is asked of sine and cosine here: the transpose theorems need no
    -- law of them (the derivative theorems do: LawfulDeriv below).
    √-nonneg : ∀ x → ¬ (O.√ s x < 0#)
    √-square : ∀ {x} → ¬ (x < 0#) → O.√ s x * O.√ s x ≈ x

  isExp : IsExp isOrderedHeytingField (O.e^ s)
  isExp = IsLog.isExp isLog

  -- agda-reals' natural exponential (M14a): the exp of isLog with
  -- 1 + x ≤ e^x, which gives exp′ = exp (Data.Real.Abstract.Derivative).
  isNaturalExp : IsNaturalExp isOrderedHeytingField (O.e^ s)
  isNaturalExp = record { isExp = isExp ; 1+≤exp = exp-≥1+ }

  field′ : OrderedHeytingField c ℓ ℓ₂ ℓ₂
  field′ = record { isOrderedHeytingField = isOrderedHeytingField }

  withExp : OrderedHeytingFieldWithExp c ℓ ℓ₂ ℓ₂
  withExp = record { orderedHeytingField = field′ ; isExp = isExp }

-- Square roots of positives are positive (agda-reals' 0<√, from
-- √-nonneg and √-square alone).
module _ {c ℓ ℓ₂} {Rs : Scalar → Semiring c ℓ}
         {ops : RealOps (λ s → Semiring.rawSemiring (Rs s))} {s : Scalar}
         (law : LawfulReal Rs ops s ℓ₂) where
  open LawfulReal law
  open Semiring (Rs s) using (Carrier; 0#; _*_)
  open IsOrderedHeytingField isOrderedHeytingField using (<⇒≤; <-respʳ-≈; sym)
  open import Data.Real.Abstract.Field.Properties isOrderedHeytingField using (0<*⇒0<ˡ)

  0<√ : ∀ {x} → 0# < x → 0# < RealOps.√ ops s x
  0<√ {x} 0<x = 0<*⇒0<ˡ (<-respʳ-≈ (sym (√-square (<⇒≤ 0<x))) 0<x) (√-nonneg x)

-- What the derivative theorems (AD.Body.Deriv) ask of a lawful model
-- in addition, beyond the laws that the transpose theorems use:
--
--   * a pseudo-ordered lattice on the scalars (agda-reals'
--     IsPseudoOrderedLattice), for the absolute value ∣ x ∣ = x ∨ - x
--     in which agda-reals states derivatives (Derivative.Base).  It is
--     not the program's max ⊔, which stays unconstrained at ties; joins
--     are unique (least upper bounds), so any choice gives the same ∣ ∣;
--   * the Archimedean property (agda-reals' IsArchimedean): the rules of
--     differentiation without bound hypotheses, exp′ = exp, log′ and √′
--     all use it;
--   * sine and cosine form an IsTrig (addition formulas, sin² + cos² = 1
--     and the small-angle bounds that pin them down, as 1 + x ≤ e^x
--     pins down e^), which gives sin′ = cos and cos′ = − sin;
--   * √ is a congruence.  With √-nonneg and √-square it makes
--     x ↦ √ (x ∨ 0) an agda-reals IsSqrt (√-clamp included), whose
--     derivative is 1/(2√x) on [a, b] with 0 < a; √ itself stays
--     unconstrained below 0, as for floats.
record LawfulDeriv {c ℓ ℓ₂} {Rs : Scalar → Semiring c ℓ}
                   {ops : RealOps (λ s → Semiring.rawSemiring (Rs s))} {s : Scalar}
                   (law : LawfulReal Rs ops s ℓ₂) : Set (c ⊔ ℓ ⊔ ℓ₂) where
  open Semiring (Rs s)
  open LawfulReal law
  private module O = RealOps ops
  infixr 6 _∨_
  infixr 7 _∧_
  field
    _∨_ _∧_       : Op₂ Carrier
    isLattice     : IsPseudoOrderedLattice _≈_ _<_ _∨_ _∧_
    isArchimedean : IsArchimedean isOrderedHeytingField
    isTrig        : IsTrig isOrderedHeytingField isLattice (O.sine s) (O.cosine s)
    √-cong        : ∀ {x y} → x ≈ y → O.√ s x ≈ O.√ s y

-- What the derivative theorems for max reductions (AD.Full.Deriv) ask
-- of ⊔ and [x ≥ y] at ties, where LawfulReal leaves them free:
--
--   * ⊔-lub: x ⊔ y is below every strict upper bound of x and y (a
--     reduction's entries that are all below its maximiser stay below
--     it, ties among them included);
--   * ≥ᶜ-≈: [x ≥ y] is 1 at a tie (the maximiser compared with the
--     maximum it produced);
--   * ⊔-ubˡ, ⊔-ubʳ: x ⊔ y is an upper bound of x and y (with ⊔-lub,
--     ⊔ is then the join of any pseudo-ordered lattice: ⊔≈∨ below,
--     which UAT.Link uses for ReLU at 0).
--
-- IEEE maximumf (which returns one of its arguments, away from NaN;
-- −0 and +0 are equal in a model) and cmpf uge satisfy all four; so do
-- the reals, classically.  Unlike
-- LawfulMax below, these are consistent with LawfulReal at the same
-- type (−∞ need not be least).
record LawfulTies {c ℓ ℓ₂} {Rs : Scalar → Semiring c ℓ}
                  {ops : RealOps (λ s → Semiring.rawSemiring (Rs s))} {s : Scalar}
                  (law : LawfulReal Rs ops s ℓ₂) : Set (c ⊔ ℓ ⊔ ℓ₂) where
  open Semiring (Rs s)
  open LawfulReal law
  private module O = RealOps ops
  field
    ⊔-lub : ∀ {x y z} → x < z → y < z → O._⊔_ s x y < z
    ≥ᶜ-≈  : ∀ {x y} → x ≈ y → O._≥ᶜ_ s x y ≈ 1#
    ⊔-ubˡ : ∀ x y → ¬ (O._⊔_ s x y < x)
    ⊔-ubʳ : ∀ x y → ¬ (O._⊔_ s x y < y)

-- With the tie laws, the program's max is the lattice join (joins are
-- unique), whichever lattice LawfulDeriv supplies.
module _ {c ℓ ℓ₂} {Rs : Scalar → Semiring c ℓ}
         {ops : RealOps (λ s → Semiring.rawSemiring (Rs s))} {s : Scalar}
         {law : LawfulReal Rs ops s ℓ₂} (dlaw : LawfulDeriv law) (ties : LawfulTies law) where
  open LawfulDeriv dlaw using (_∨_; isLattice)
  open LawfulTies ties using (⊔-lub; ⊔-ubˡ; ⊔-ubʳ)
  open Semiring (Rs s) using (_≈_)
  open import Upstream.Lattice.Properties isLattice using (⊔-unique)

  ⊔≈∨ : ∀ x y → RealOps._⊔_ ops s x y ≈ x ∨ y
  ⊔≈∨ x y = ⊔-unique (⊔-ubˡ x y) (⊔-ubʳ x y) ⊔-lub

-- Max-reductions: ⊔ with the unit −∞ is a bounded join-semilattice.
-- (Separate from LawfulReal: an ordered field has no least element, so
-- a model has −∞ on a carrier where the field laws hold away from it,
-- as for floats or the extended reals.)
record LawfulMax {c ℓ} (Rs : Scalar → Semiring c ℓ)
                 (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
                 (s : Scalar) : Set (c ⊔ ℓ) where
  open Semiring (Rs s)
  private module O = RealOps ops
  field
    isMaxMonoid : IsIdempotentCommutativeMonoid _≈_ (O._⊔_ s) (O.-∞ s)

  monoid : Monoid c ℓ
  monoid = record { isMonoid = IsIdempotentCommutativeMonoid.isMonoid isMaxMonoid }
