{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The link to the compiler for any activation (UAT.md, phase 7, step
-- 10): shallow σ-networks (UAT.Net.Shallow) are NN.MLP's two-layer MLP
-- with the activation actᵗ f, batch 1, one output, in the reference
-- semantics of any lawful model.  UAT.Link.MLP is the case of ReLU.
--
--   fromPoint, params, ∑-Σ   as in UAT.Link.MLP: the point as a batch of
--                    one row, W₁ (i , j) = w j i, b₁ j = b j, W₂ (j , 0) = c j
--   module Act f σ sem   for a program activation f : Body₁ s and an
--                    abstract σ whose agreement is
--                      sem : v ≈ x → ⟦ f ⟧ (v , tt) ≈ σ x
--                    (the body's reference semantics at a value that is
--                    ≈ x; this makes σ respect ≈ on the values it is used
--                    at, and no other property of σ is assumed):
--     mlpᴬ           model (dense ⊳ actᵗ f ▹ dense)
--     mlp-link       ⟦ mlpᴬ ⟧ (fromPoint d p , params d N) (0 , 0) ≈ ⟦ N ⟧ˢ d σ p
--     mlp-universal  Shallow-UAT σ d l u → every uniformly continuous
--                    target on the box is approximated by MLPs
--
-- Only LawfulReal and LawfulDeriv (for the lattice of the statements of
-- UAT.Base) are needed: the model facts about f are in sem.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv)

module UAT.Link.ActMLP
  {k ℓ ℓ₂} (Rs : Scalar → Semiring k ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (law : LawfulReal Rs ops s ℓ₂) (dlaw : LawfulDeriv law) where

open import Data.Fin.Base using (zero; toℕ)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Level using (lift)

open import Signature.Linalg using (module Reference)
import Signature.Linalg.Named as N
open import NN.MLP using (Params₂; Batch; denseᵗ; dense)
open import NN.Layer using (_▹_; _⊳_; model)
open import NN.Activation using (actᵗ)
open import Surface.Linalg using (fun₂; Body₁; body₁)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ; module Ar)
open N.Laws Rs ops using (matmul-entry)
open LawfulReal law using (isFloatˢ; isOrderedHeytingField)
open LawfulDeriv dlaw using (isLattice)
open Semiring (Rs s) using (Carrier; _≈_; _+_; _*_)

F = isOrderedHeytingField
L = isLattice

open IsOrderedHeytingField F
  using (refl; sym; trans; +-cong; +-congʳ; +-congˡ; +-identityˡ; *-congʳ; *-comm; +-comm; -‿cong; ≤-respˡ-≈)
open import Data.Real.Abstract.Field.Abs F L using (∣∣-cong)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-split)
open import Linear.Sum.Base (Semiring.rawSemiring (Rs s)) using (∑ᶠ)
open import Linear.Sum (Rs s) using (∑ᶠ-cong)

open import UAT.Base F L using (Point; Universal; IsUniformlyContinuousᴮ)
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ)
open import UAT.Act.Base F L using (Shallow-UAT)

------------------------------------------------------------------------
-- From networks to parameters, from points to batches

fromPoint : ∀ d → Point → ⟦ Batch 1 d s ⟧ₒ
fromPoint d p (_ , i) = p (toℕ i)

params : ∀ d (N : Shallow) → ⟦ Params₂ s isFloatˢ d (Shallow.h N) 1 ⟧ₒ
params d N =
  ((λ { (i , j) → w (toℕ j) (toℕ i) }) , (λ j → b (toℕ j))) ,
  ((λ { (j , _) → c (toℕ j) }) , (λ _ → c₀))
  where open Shallow N

-- The compiler's sums over Fin n are agda-reals' sums over ℕ below n.
∑-Σ : ∀ n (φ : ℕ → Carrier) → ∑ᶠ n (λ i → φ (toℕ i)) ≈ (Σ[< n ] φ)
∑-Σ ℕ.zero    φ = refl
∑-Σ (ℕ.suc n) φ =
  trans (+-cong (sym (+-identityˡ (φ 0))) (∑-Σ n (λ i → φ (ℕ.suc i))))
        (sym (Σ-split φ 1 n))

-- The pre-activation of hidden unit j.
inner : ∀ d (N : Shallow) (p : Point) → ℕ → Carrier
inner d N p j = (Σ[< d ] λ i → w j i * p i) + b j
  where open Shallow N

-- The first layer, as a tensor.
dense₁ : ∀ d (N : Shallow) (p : Point) → ⟦ Batch 1 (Shallow.h N) s ⟧ₒ
dense₁ d N p =
  ⟦ fun₂ (λ x q → denseᵗ {s = s} {b = 1} {d} {Shallow.h N} x q) ⟧ (fromPoint d p , proj₁ (params d N))

pre-entry : ∀ d (N : Shallow) (p : Point) j → dense₁ d N p (zero , j) ≈ inner d N p (toℕ j)
pre-entry d N p j = +-congʳ (trans (matmul-entry s 1 d h x _ zero j)
  (trans (∑ᶠ-cong d (λ i → *-comm (p (toℕ i)) (w (toℕ j) (toℕ i))))
         (∑-Σ d (λ i → w (toℕ j) i * p i))))
  where open Shallow N
        x = fromPoint d p

------------------------------------------------------------------------
-- The link, for a program activation f and an abstract σ

module Act (f : Body₁ s) (σ : Carrier → Carrier)
           (sem : ∀ {v x} → v ≈ x → Ar.⟦ body₁ f ⟧ (v , lift _) ≈ σ x) where

  mlpᴬ : ∀ b n h m → _
  mlpᴬ b n h m = model (dense s isFloatˢ b n h ⊳ actᵗ f ▹ dense s isFloatˢ b h m)

  module _ d (N : Shallow) (p : Point) where
    open Shallow N

    private
      θ = params d N

    mlp-link : ⟦ mlpᴬ 1 d h 1 ⟧ (fromPoint d p , θ) (zero , zero) ≈ ⟦ N ⟧ˢ d σ p
    mlp-link = trans (+-congʳ (trans (matmul-entry s 1 h 1
                  (λ z → Ar.⟦ body₁ f ⟧ (dense₁ d N p z , lift _)) (proj₁ (proj₂ θ)) zero zero)
      (trans (∑ᶠ-cong h (λ j → trans (*-congʳ (sem (pre-entry d N p j))) (*-comm _ (c (toℕ j)))))
             (∑-Σ h (λ j → c j * σ (inner d N p j))))))
      (+-comm _ c₀)

  ----------------------------------------------------------------------
  -- Universality

  -- MLPs d → h → 1 with any hidden width, as functions of a point.
  MLP : ℕ → Set _
  MLP d = Σ[ h ∈ ℕ ] ⟦ Params₂ s isFloatˢ d h 1 ⟧ₒ

  ⟦_⟧ᵐ : ∀ {d} → MLP d → Point → Carrier
  ⟦_⟧ᵐ {d} (h , θ) p = ⟦ mlpᴬ 1 d h 1 ⟧ (fromPoint d p , θ) (zero , zero)

  mlp-universal : ∀ d l u → Shallow-UAT σ d l u →
    Universal d (MLP d) ⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)
  mlp-universal d l u uat f uc n = (Shallow.h N , params d N) , within
    where
    N = proj₁ (uat f uc n)
    within : ∀ q q∈ → _
    within q q∈ = ≤-respˡ-≈ (∣∣-cong (+-congˡ (-‿cong (sym (mlp-link d N q)))))
                            (proj₂ (uat f uc n) q q∈)
