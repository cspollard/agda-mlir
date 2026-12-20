{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The link to the compiler (UAT.md, phase 2): every shallow ReLU
-- network (UAT.Net.Shallow) is NN.MLP's two-layer MLP, batch 1, one
-- output, in the reference semantics of any lawful model.
--
--   params d N       the MLP's parameters for N (UAT.Link.ActMLP):
--                      W₁ (i , j) = w j i,  b₁ j = b j,
--                      W₂ (j , 0) = c j,    b₂ 0 = c₀
--   fromPoint d p    the batch of one row (p 0, …, p (d − 1))
--   mlp-link         ⟦ mlp₂ ⟧ (fromPoint d p , params d N) (0 , 0)
--                      ≈ ⟦ N ⟧ˢ d relu p
--   mlp-universal    universality transfers from Shallow to the MLP
--   relu-uat-mlp     the phase-1 theorem for NN.MLP on [ l , u ]
--
-- The program's relu is its max with 0, which LawfulReal leaves free
-- at 0; with LawfulTies it is the lattice join (Semantics.Lawful.⊔≈∨),
-- so the model needs LawfulDeriv (the lattice, Archimedes) and
-- LawfulTies at the float type s.
--
-- This is the case σ = relu of UAT.Link.ActMLP (phase 7, step 10),
-- which has the proofs: fromPoint, params, ∑-Σ, inner, pre-entry and
-- the link for any program activation are there; here only
--   relu-sem   the reference semantics of the program's relu is relu
-- is proved, and mlp-link, mlp-universal are the general ones at it
-- (mlp₂ and mlpᴬ for relu are the same term).  With UAT.Link.ActMLP,
-- UAT.Link.ActDeep and UAT.Link.Deep, and UAT.Link.Activations, the
-- only UAT modules that import the compiler (UAT.md §2).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies; ⊔≈∨)

module UAT.Link.MLP
  {k ℓ ℓ₂} (Rs : Scalar → Semiring k ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (law : LawfulReal Rs ops s ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law) where

open import Data.Fin.Base using (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Level using (lift)

open import Signature.Linalg using (module Reference)
open import NN.MLP using (mlp₂; Params₂; Batch)
open import Surface.Linalg using (Body₁; body₁; max; lit)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ; module Ar)
open LawfulReal law using (isFloatˢ; isOrderedHeytingField)
open LawfulDeriv dlaw using (isLattice; isArchimedean)
open Semiring (Rs s) using (Carrier; _≈_)
private module O = RealOps ops

F = isOrderedHeytingField
L = isLattice

open IsOrderedHeytingField F using (refl; trans)
open IsPseudoOrderedLattice L using (⊔-cong)

open import UAT.Base F L using (Point; Universal; IsUniformlyContinuousᴮ)
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ; relu; ReLU-UAT)
open import UAT.ReLU.Interval F L using (relu-uat)
open import UAT.Link.ActMLP Rs ops s law dlaw
  using (fromPoint; params; ∑-Σ; inner; pre-entry)
  public
import UAT.Link.ActMLP Rs ops s law dlaw as A

-- The program's relu, as a body: max a 0.
reluB : Body₁ s
reluB a = max {fl = isFloatˢ} a (lit 0)

-- Its semantics is the lattice's relu: at 0 the program's max is free
-- (LawfulReal), and LawfulTies makes it the join.
relu-sem : ∀ {v x} → v ≈ x → Ar.⟦ body₁ reluB ⟧ (v , lift _) ≈ relu x
relu-sem e = trans (⊔≈∨ dlaw ties _ _) (⊔-cong e refl)

-- The link and universality, as the general ones at relu.  mlp₂ is
-- mlpᴬ for relu: the same term (NN.MLP.relu is actᵗ reluB).
module _ d (N : Shallow) (p : Point) where
  open Shallow N

  mlp-link : ⟦ mlp₂ s isFloatˢ 1 d h 1 ⟧ (fromPoint d p , params d N) (zero , zero) ≈ ⟦ N ⟧ˢ d relu p
  mlp-link = A.Act.mlp-link reluB relu relu-sem d N p

-- MLPs d → h → 1 with any hidden width, as functions of a point.
MLP : ℕ → Set _
MLP d = Σ[ h ∈ ℕ ] ⟦ Params₂ s isFloatˢ d h 1 ⟧ₒ

⟦_⟧ᵐ : ∀ {d} → MLP d → Point → Carrier
⟦_⟧ᵐ {d} (h , θ) p = ⟦ mlp₂ s isFloatˢ 1 d h 1 ⟧ (fromPoint d p , θ) (zero , zero)

mlp-universal : ∀ d l u → ReLU-UAT d l u →
  Universal d (MLP d) ⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)
mlp-universal = A.Act.mlp-universal reluB relu relu-sem

-- The one-dimensional theorem of phase 1, for NN.MLP.
relu-uat-mlp : ∀ l u → Universal 1 (MLP 1) ⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ 1 l u)
relu-uat-mlp l u = mlp-universal 1 l u (relu-uat isArchimedean l u)
