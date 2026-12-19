{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The link to the compiler (UAT.md, phase 2): every shallow ReLU
-- network (UAT.Net.Shallow) is NN.MLP's two-layer MLP, batch 1, one
-- output, in the reference semantics of any lawful model.
--
--   params d N       the MLP's parameters for N:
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
-- LawfulTies at the float type s.  With UAT.Link.Deep, the only UAT
-- modules that import the compiler (UAT.md §2).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies; ⊔≈∨)

module UAT.Link.MLP
  {k ℓ ℓ₂} (Rs : Scalar → Semiring k ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (law : LawfulReal Rs ops s ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law) where

open import Data.Fin.Base using (zero; suc; toℕ)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)

open import Signature.Linalg using (module Reference)
import Signature.Linalg.Named as N
open import NN.MLP using (mlp₂; Params₂; Batch; denseᵗ)
open import Surface.Linalg using (fun₂)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ)
open N.Laws Rs ops using (matmul-entry)
open LawfulReal law using (isFloatˢ; isOrderedHeytingField)
open LawfulDeriv dlaw using (isLattice; isArchimedean)
open Semiring (Rs s) using (Carrier; 0#; _≈_; _+_; _*_)
private module O = RealOps ops

F = isOrderedHeytingField
L = isLattice

open IsOrderedHeytingField F
  using (_-_; refl; sym; trans; +-cong; +-congʳ; +-congˡ; *-congʳ;
         *-comm; +-comm; +-identityˡ; -‿cong; ≤-respˡ-≈)
open IsPseudoOrderedLattice L using (⊔-cong)
open import Data.Real.Abstract.Field.Abs F L using (∣∣-cong)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-split)
open import Linear.Sum (Rs s) using (∑ᶠ-cong)
open import Linear.Sum.Base (Semiring.rawSemiring (Rs s)) using (∑ᶠ)

open import UAT.Base F L using (Point; Universal; IsUniformlyContinuousᴮ)
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ; relu; ReLU-UAT)
open import UAT.ReLU.Interval F L using (relu-uat)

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

------------------------------------------------------------------------
-- The link

module _ d (N : Shallow) (p : Point) where
  open Shallow N

  -- The pre-activation of hidden unit j.
  inner : ℕ → Carrier
  inner j = (Σ[< d ] λ i → w j i * p i) + b j

  private
    θ = params d N
    x = fromPoint d p

    -- The first layer, as a tensor.
    dense₁ : ⟦ Batch 1 h s ⟧ₒ
    dense₁ = ⟦ fun₂ (λ x q → denseᵗ {s = s} {b = 1} {d} {h} x q) ⟧ (x , proj₁ θ)

  pre-entry : ∀ j → dense₁ (zero , j) ≈ inner (toℕ j)
  pre-entry j = +-congʳ (trans (matmul-entry s 1 d h x _ zero j)
    (trans (∑ᶠ-cong d (λ i → *-comm (p (toℕ i)) (w (toℕ j) (toℕ i))))
           (∑-Σ d (λ i → w (toℕ j) i * p i))))

  -- The program's relu is the lattice's, at every hidden unit.
  hidden : ∀ j → O._⊔_ s (dense₁ (zero , j)) 0# ≈ relu (inner (toℕ j))
  hidden j = trans (⊔≈∨ dlaw ties _ _) (⊔-cong (pre-entry j) refl)

  mlp-link : ⟦ mlp₂ s isFloatˢ 1 d h 1 ⟧ (x , θ) (zero , zero) ≈ ⟦ N ⟧ˢ d relu p
  mlp-link = trans (+-congʳ (trans (matmul-entry s 1 h 1 (λ z → O._⊔_ s (dense₁ z) 0#) (proj₁ (proj₂ θ)) zero zero)
    (trans (∑ᶠ-cong h (λ j → trans (*-congʳ (hidden j)) (*-comm _ (c (toℕ j)))))
           (∑-Σ h (λ j → c j * relu (inner j))))))
    (+-comm _ c₀)

------------------------------------------------------------------------
-- Universality

-- MLPs d → h → 1 with any hidden width, as functions of a point.
MLP : ℕ → Set _
MLP d = Σ[ h ∈ ℕ ] ⟦ Params₂ s isFloatˢ d h 1 ⟧ₒ

⟦_⟧ᵐ : ∀ {d} → MLP d → Point → Carrier
⟦_⟧ᵐ {d} (h , θ) p = ⟦ mlp₂ s isFloatˢ 1 d h 1 ⟧ (fromPoint d p , θ) (zero , zero)

mlp-universal : ∀ d l u → ReLU-UAT d l u →
  Universal d (MLP d) ⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ d l u)
mlp-universal d l u uat f uc n = (Shallow.h N , params d N) , within
  where
  N = proj₁ (uat f uc n)
  within : ∀ q q∈ → _
  within q q∈ = ≤-respˡ-≈ (∣∣-cong (+-congˡ (-‿cong (sym (mlp-link d N q)))))
                          (proj₂ (uat f uc n) q q∈)

-- The one-dimensional theorem of phase 1, for NN.MLP.
relu-uat-mlp : ∀ l u → Universal 1 (MLP 1) ⟦_⟧ᵐ l u (IsUniformlyContinuousᴮ 1 l u)
relu-uat-mlp l u = mlp-universal 1 l u (relu-uat isArchimedean l u)
