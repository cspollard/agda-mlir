{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Aggregation over an axis: the one operator behind deep sets, message
-- passing and attention (PLAN.md §4, "Set, graph and attention models").
--
--   aggregate x     x : Tsr (ι N ⊗ Q), summed over the first axis,
--                   result Tsr Q.  Deep sets use Q = ι K (NN.Set); the
--                   messages of a graph, laid out (w, v, k), use
--                   Q = ι n ⊗ ι K (NN.Graph).
--   Laws.aggregate-entry   an entry is  Σᵢ x(i, q)
--   Laws.∑ᶠ-perm           a sum over Fin N does not see a bijection
--                          of Fin N, in any semiring (commutativity of +)
--   Laws.aggregate-perm    so aggregate is invariant under permuting
--                          the aggregated axis: this is the one
--                          permutation lemma; invariance of deep sets
--                          and of a graph round are instances.
--
-- Attention aggregates with softmax weights: Σⱼ wⱼ(s) vⱼ.  Its weights
-- are equivariant (NN.Attention.Laws), and the same ∑ᶠ-perm gives the
-- invariance of the weighted sum; see weighted-perm.
------------------------------------------------------------------------

module NN.Aggregate where

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)

open import Syntax.Ty using (Scalar)
open import Linear.Index using (Prod; ι; _⊗_; π₂ⁱ; results; ⟦⟧-π₂)
open import Signature.Linalg using (Tsr; distinct; module Reference)
open import Signature.Real using (RealOps)
open import Surface.Linalg using (Tm; Cx; fun₁; sum[_])

-- The reduction π₂ⁱ reduces distinct axes when Q does.
Valid : ℕ → Prod → Set
Valid N Q = True (distinct (results (π₂ⁱ {ι N} {Q})))

aggregate : ∀ {s Γ N Q} → .(Valid N Q) → Tm Γ (Tsr (ι N ⊗ Q) s) → Tm Γ (Tsr Q s)
aggregate {N = N} {Q} v x = sum[ π₂ⁱ ] {v} x

------------------------------------------------------------------------
-- Sums are insensitive to permutations (the standard library's
-- sum-permute, for ∑ᶠ).

module Sums {c ℓ} (R : Semiring c ℓ) where
  open Semiring R using (Carrier; _≈_; +-commutativeMonoid; refl; _*_)
  open import Linear.Sum.Base (Semiring.rawSemiring R) using (∑ᶠ)
  import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CM
  open import Data.Vec.Functional using (Vector; rearrange)
  open import Relation.Binary.Reasoning.Setoid (Semiring.setoid R)
  open Semiring R using (trans; sym; +-cong)

  ∑ᶠ≈sum : ∀ n (f : Fin n → Carrier) → ∑ᶠ n f ≈ CM.sum f
  ∑ᶠ≈sum zero    f = refl
  ∑ᶠ≈sum (suc n) f = +-cong refl (∑ᶠ≈sum n (λ i → f (Fin.suc i)))
    where import Data.Fin.Base as Fin

  ∑ᶠ-perm : ∀ n (π : Permutation′ n) (f : Fin n → Carrier) →
            ∑ᶠ n (λ j → f (π ⟨$⟩ʳ j)) ≈ ∑ᶠ n f
  ∑ᶠ-perm n π f =
    trans (∑ᶠ≈sum n _) (trans (sym (CM.sum-permute f π)) (sym (∑ᶠ≈sum n f)))

  -- A weighted sum, with weights that follow the permutation, is
  -- invariant (the form attention takes).
  weighted-perm : ∀ n (π : Permutation′ n) (w v : Fin n → Carrier) →
                  ∑ᶠ n (λ j → _*_ (w (π ⟨$⟩ʳ j)) (v (π ⟨$⟩ʳ j)))
                  ≈ ∑ᶠ n (λ j → _*_ (w j) (v j))
  weighted-perm n π w v = ∑ᶠ-perm n π (λ j → _*_ (w j) (v j))

------------------------------------------------------------------------
-- Laws

module Laws {c ℓ} (Rs : Scalar → Semiring c ℓ)
            (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) where
  open Reference (λ s → Semiring.rawSemiring (Rs s)) ops
  open import Linear.Sum.Base using (∑)
  import Linear.Shape as Sh
  open import Linear.Index using (⌜_⌝; P)
  import Relation.Binary.PropositionalEquality.Core as ≡
  open import Surface.Linalg using (compile; ⟪_⟫)

  private
    module R s = Semiring (Rs s)

  -- An entry of the aggregate: the sum over the first axis.
  aggregate-entry : ∀ s N Q .(v : Valid N Q) X q →
    R._≈_ s (⟦ fun₁ (λ x → aggregate {s = s} v x) ⟧ X q)
            (∑ (R.rawSemiring s) (Sh.ι N) (λ i → X (i , q)))
  aggregate-entry s N Q v X q =
    R.trans s (∑-cong (Sh.ι N) (λ i → ∑-cong ⌜ Q ⌝ (λ u →
                 R.reflexive s (≡.cong (λ w → R._*_ s (δ ⌜ Q ⌝ q w) (X (i , u))) (⟦⟧-π₂ i u)))))
              (∑-cong (Sh.ι N) (λ i → ∑-δˡ ⌜ Q ⌝ q (λ u → X (i , u))))
    where open import Linear.Sum (Rs s) using (∑-cong; ∑-δˡ; δ)

  -- Permuting the aggregated axis does not change the aggregate.
  aggregate-perm : ∀ s N Q .(v : Valid N Q) (π : Permutation′ N) X q →
    R._≈_ s (⟦ fun₁ (λ x → aggregate {s = s} v x) ⟧ (λ { (i , u) → X (π ⟨$⟩ʳ i , u) }) q)
            (⟦ fun₁ (λ x → aggregate {s = s} v x) ⟧ X q)
  aggregate-perm s N Q v π X q =
    R.trans s (aggregate-entry s N Q v _ q)
      (R.trans s (Sums.∑ᶠ-perm (Rs s) N π (λ i → X (i , q)))
                 (R.sym s (aggregate-entry s N Q v X q)))

  -- The same, for a term in any context.
  aggregate-entryᵗ : ∀ {Γ} s N Q .(v : Valid N Q) (x : Tm Γ (Tsr (ι N ⊗ Q) s))
                     (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) q →
    R._≈_ s (⟦ compile (aggregate v x) ⟧ ρ q)
            (∑ (R.rawSemiring s) (Sh.ι N) (λ i → ⟦ compile x ⟧ ρ (i , q)))
  aggregate-entryᵗ s N Q v x ρ q =
    R.trans s (∑-cong (Sh.ι N) (λ i → ∑-cong ⌜ Q ⌝ (λ u →
                 R.reflexive s (≡.cong (λ w → R._*_ s (δ ⌜ Q ⌝ q w) (⟦ compile x ⟧ ρ (i , u))) (⟦⟧-π₂ i u)))))
              (∑-cong (Sh.ι N) (λ i → ∑-δˡ ⌜ Q ⌝ q (λ u → ⟦ compile x ⟧ ρ (i , u))))
    where open import Linear.Sum (Rs s) using (∑-cong; ∑-δˡ; δ)
