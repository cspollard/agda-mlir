{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- SiLU (swish) x · logistic x (UAT.md, phase 7, step 9).
--
--   logistic-symGate   SymGate 1 logistic (UAT.Act.Gated)
--   silu-relu-like     ReLULike 1 silu: ∣ x logistic x − relu x ∣ ≤ 1
--   silu-uat           IsArchimedean → ∀ d l u → Shallow-UAT silu d l u
--
-- The gate bounds are x · logistic (− x) ≤ 1, from 1 + y ≤ exp y.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module UAT.Act.SiLU
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (N : IsNaturalExp F exp) where

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)

open import UAT.Act.Base F L using (Shallow-UAT)
open import UAT.Act.ReLULike F L using (ReLULike)
open import UAT.Act.Gated F L using (SymGate; gated-like; symGate-gated; gated-uat)
open import UAT.Act.Logistic F L N
  using (logistic; logistic-cong; 0<logistic; logistic-sym; logistic-gate)

logistic-symGate : SymGate 1# logistic
logistic-symGate = record
  { g-cong   = logistic-cong
  ; g-nonneg = λ x → <⇒≤ (0<logistic x)
  ; g-sym    = logistic-sym
  ; g-tail   = λ u _ → logistic-gate u
  }

silu : Op₁ A
silu x = x * logistic x

silu-relu-like : ReLULike 1# silu
silu-relu-like = gated-like (symGate-gated logistic-symGate)

silu-uat : IsArchimedean → ∀ d l u → Shallow-UAT silu d l u
silu-uat arch = gated-uat arch logistic-symGate
