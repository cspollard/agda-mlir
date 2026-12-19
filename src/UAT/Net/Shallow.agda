{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- One-hidden-layer networks with a pointwise activation σ, as
-- mathematical objects (not programs: UAT.Link relates them to
-- NN.MLP):
--
--   ⟦ N ⟧ x = c₀ + Σⱼ cⱼ · σ (Σᵢ wⱼᵢ · xᵢ + bⱼ)
--
-- with relu x = x ⊔ 0 the lattice join of agda-reals (total, and
-- continuous: no tie case, unlike the program's max).  The statement
-- of the first theorem to prove (UAT.md, phase 1):
--
--   ReLU-UAT d l u   shallow ReLU networks are universal for uniformly
--                    continuous functions on the box [ l , u ] ⊆ Aᵈ
--
-- At d = 1 the proof is the piecewise-linear interpolant (UAT.md);
-- for d > 1 a single hidden layer still suffices (Leshno et al.), but
-- the constructive route goes through deep networks (UAT.Net.Deep).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Net.Shallow
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base using (ℕ)

open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)
open import UAT.Base F L

-- A network of width h on Aᵈ (families indexed by ℕ, of which the
-- first h units and d inputs count, as for Point).
record Shallow : Set a where
  field
    h  : ℕ
    w  : ℕ → ℕ → A     -- input weights wⱼᵢ
    b  : ℕ → A         -- hidden biases
    c  : ℕ → A         -- output weights
    c₀ : A             -- output bias

-- Its semantics on Aᵈ for an activation σ.
⟦_⟧ˢ : Shallow → (d : ℕ) → Op₁ A → Point → A
⟦ N ⟧ˢ d σ x = c₀ + (Σ[< h ] λ j → c j * σ ((Σ[< d ] λ i → w j i * x i) + b j))
  where open Shallow N

relu : Op₁ A
relu x = x ⊔ 0#

ReLU-UAT : (d : ℕ) (l u : Point) → Set _
ReLU-UAT d l u =
  Universal d Shallow (λ N → ⟦ N ⟧ˢ d relu) l u (IsUniformlyContinuousᴮ d l u)
