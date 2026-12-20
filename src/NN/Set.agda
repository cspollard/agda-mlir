{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Deep sets (PLAN.md §4, "Set, graph and attention models", step 2):
-- a network ρ (Σᵢ φ xᵢ) on N elements, as a layer.
--
--   deepSet v φ ρ   Layer (Batch N d) (Batch 1 m), in three parts:
--                   φ, a layer on the batch of N elements (Batch N d →
--                   Batch N K); the sum over the element axis
--                   (NN.Aggregate.aggregate, to Tsr (ι K)) broadcast
--                   to Batch 1 K by an index map (poolˢ); and ρ.
--   setNet          φ and ρ stacks of dense layers (NN.Stack) with an
--                   activation between them
--
-- Laws (NN.Aggregate has the permutation lemma, used once):
--   poolˢ-entry     an entry of the pooled batch is Σᵢ y(i, k)
--   deepSet-perm    invariance under every permutation of the rows, in
--                   any semiring, when φ acts row by row (RowEq, which
--                   NN.Stack.Laws proves for stacks) and ρ respects ≈
------------------------------------------------------------------------

module NN.Set where

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (Vec)

open import Syntax.Ty using (Scalar)
open import Linear.Index using (ι; _⊗_; π₂ⁱ; ⟦⟧-id)
open import Linear.Index.Affine using (fromⁱ)
open import Signature.Arith using (isFloat)
open import Signature.Linalg using (Tsr; module Reference)
open import Signature.Real using (RealOps)
open import Surface.Linalg using (Tm; Cx; Body₁; map₁; compile; ⟪_⟫; fst; snd)
open import NN.Layer using (Layer; Par; fwd; _▹_; _⊳_)
open import NN.MLP using (Batch)
open import NN.Aggregate using (Valid; aggregate)
import NN.Aggregate as Agg
import NN.Stack as St
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

-- Sum over the element axis, broadcast to a batch of one.
poolˢ : ∀ {s : Scalar} {Γ : Cx} {N K} → .(Valid N (ι K)) → Tm Γ (Batch N K s) → Tm Γ (Batch 1 K s)
poolˢ v x = map₁ (fromⁱ π₂ⁱ) (λ a → a) (aggregate v x)

deepSet : ∀ {s N d K m} → .(Valid N (ι K)) →
          Layer (Batch N d s) (Batch N K s) → Layer (Batch 1 K s) (Batch 1 m s) →
          Layer (Batch N d s) (Batch 1 m s)
deepSet v φ ρ = φ ⊳ (λ x → poolˢ v x) ▹ ρ

-- The layer, by its parts.
deepSet-fwd : ∀ {s Γ N d K m} .(v : Valid N (ι K)) (φ : Layer (Batch N d s) (Batch N K s))
              (ρ : Layer (Batch 1 K s) (Batch 1 m s)) (x : Tm Γ (Batch N d s))
              (p : Tm Γ (Par (deepSet v φ ρ))) →
              fwd (deepSet v φ ρ) x p ≡ fwd ρ (poolˢ v (fwd φ x (fst p))) (snd p)
deepSet-fwd v φ ρ x p = refl

-- Stacks of dense layers for φ and ρ (activation f between layers):
-- the standard deep-sets network with widths ws, K latent features, us.
module _ (s : Scalar) .(fl : True (isFloat s)) (f : Body₁ s) where
  setNet : ∀ N d {D} (ws : Vec ℕ D) K {E} (us : Vec ℕ E) m →
           .(vN : Valid N (ι K)) → .(St.Valid (ι N)) → .(St.Valid (ι 1)) →
           Layer (Batch N d s) (Batch 1 m s)
  setNet N d ws K us m v vφ vρ =
    deepSet v (St.stackᶻ s fl f (ι N) vφ d ws K) (St.stackᶻ s fl f (ι 1) vρ K us m)

------------------------------------------------------------------------
-- Laws

module Laws {c ℓ} (Rs : Scalar → Semiring c ℓ)
            (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) where
  open Reference (λ s → Semiring.rawSemiring (Rs s)) ops
  open import Linear.Sum.Base using (∑)
  import Linear.Shape as Sh
  open Agg.Laws Rs ops using (aggregate-entryᵗ)
  open St.Laws Rs ops using (RowEq)

  private
    module R s = Semiring (Rs s)

  -- An entry of the pooled batch: the sum of the features over the elements.
  poolˢ-entry : ∀ {Γ} s {N K} .(v : Valid N (ι K)) (u : Tm Γ (Batch N K s))
                (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) z k →
                R._≈_ s (⟦ compile (poolˢ v u) ⟧ ρ (z , k))
                        (∑ (R.rawSemiring s) (Sh.ι N) (λ i → ⟦ compile u ⟧ ρ (i , k)))
  poolˢ-entry s {N} {K} v u ρ z k = aggregate-entryᵗ s N (ι K) v u ρ k

  -- Invariance under every permutation of the rows: if the rows of x′
  -- are those of x, permuted, a deep-sets layer gives the same result.
  -- φ acts row by row, ρ respects ≈ (RowEq with the identity).
  deepSet-perm : ∀ {Γ} s {N d K m} .(v : Valid N (ι K)) (π : Permutation′ N)
                 (φ : Layer (Batch N d s) (Batch N K s)) (ρ : Layer (Batch 1 K s) (Batch 1 m s)) →
                 RowEq φ (π ⟨$⟩ʳ_) → RowEq ρ (λ z → z) →
                 (x x′ : Tm Γ (Batch N d s)) (p : Tm Γ (Par (deepSet v φ ρ))) (ρ′ : ⟦ ⟪ Γ ⟫ ⟧ₒ) →
                 (∀ i j → R._≈_ s (⟦ compile x′ ⟧ ρ′ (i , j)) (⟦ compile x ⟧ ρ′ (π ⟨$⟩ʳ i , j))) →
                 ∀ z k → R._≈_ s (⟦ compile (fwd (deepSet v φ ρ) x′ p) ⟧ ρ′ (z , k))
                                 (⟦ compile (fwd (deepSet v φ ρ) x p) ⟧ ρ′ (z , k))
  deepSet-perm s {N} {d} {K} v π φ ρ Eφ Eρ x x′ p ρ′ h z k =
    Eρ (poolˢ v (fwd φ x (fst p))) (poolˢ v (fwd φ x′ (fst p))) (snd p) ρ′ pooled z k
    where
    open import Linear.Sum (Rs s) using (∑-cong)
    pooled : ∀ z′ j → R._≈_ s (⟦ compile (poolˢ v (fwd φ x′ (fst p))) ⟧ ρ′ (z′ , j))
                              (⟦ compile (poolˢ v (fwd φ x (fst p))) ⟧ ρ′ (z′ , j))
    pooled z′ j =
      R.trans s (poolˢ-entry s v (fwd φ x′ (fst p)) ρ′ z′ j)
     (R.trans s (∑-cong (Sh.ι N) (λ i → Eφ x x′ (fst p) ρ′ h i j))
     (R.trans s (Agg.Sums.∑ᶠ-perm (Rs s) N π (λ i → ⟦ compile (fwd φ x (fst p)) ⟧ ρ′ (i , j)))
                (R.sym s (poolˢ-entry s v (fwd φ x (fst p)) ρ′ z′ j))))
