{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- NN.MLP.Deriv's theorem, applied from another module.  Nothing new is
-- proved.  It is here so that the project's check fails if the theorem
-- again becomes too costly to use: with its assumption and conclusion
-- spelled out, Agda evaluated the compiler to match the types, and a
-- caller did not check in 200 s.  (NN.CNN.Witness plays the same part
-- for the CNN.)
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Signature.Arith using (isFloat)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)
open import Data.Nat.Base using (ℕ)
open import Signature.Full using (Σ)

module NN.MLP.Caller {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law)
  (fl₀ : True (isFloat s₀))
  (l u : Semiring.Carrier (Rs s₀)) (l<u : LawfulReal._<_ law l u) where

open import NN.MLP.Deriv Rs ops cops s₀ law dlaw ties fl₀ l u l<u
open import AD.Full.Deriv Rs ops cops s₀ law dlaw ties fl₀ l u l<u using (D; ℝ)
import AD.Full.EndToEnd Rs ops cops s₀ law dlaw ties fl₀ l u l<u as E2E
import AD.Full.Semantics Rs ops cops s₀ law as FC
import Semantics.Reference
private module Rf = Semantics.Reference (λ s → Semiring.rawSemiring (Rs s))
open import Syntax.Free.Universal Σ Rf.RefCC Rf.⟦_⟧ᵀ using (⟦_⟧ₒ)

module _ (b′ n h m′ : ℕ) where
  caller : ∀ {g} → Compiles b′ n h m′ g →
           ∀ q q′ → D (Inputs b′ n h m′) q q′ → NoKink b′ n h m′ q → UniformRows b′ n h m′ q →
           E2E.IsGradient (loss b′ n h m′) g q q′
  caller = mlp-gradient b′ n h m′
