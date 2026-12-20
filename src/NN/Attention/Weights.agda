{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The softmax weights of attention and their permutation laws
-- (PLAN.md §4, "Set, graph and attention models", step 6).
--
-- The softmax of NN.Attention runs over the index map
-- g (h, i, j) = (h, i).  Its fibre sums are plain sums over j
-- (scatter-attn), so with NN.Softmax.Stable.softmaxᵗ-plain an entry of
-- the weights is
--
--   w h i j = exp (S h i j) / Σⱼ′ exp (S h i j′).
--
-- The weights' permutation law is NN.Attention.Equivariance.weight-perm,
-- which uses scatter-attn.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)

module NN.Attention.Weights {c ℓ} (Rs : Scalar → Semiring c ℓ) (s : Scalar) where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)

open import Linear.Index using (Prod; P; ι; _⊗_; π₁ⁱ; π₂ⁱ; _∘ⁱ_; _⇒ⁱ_; ⌜_⌝) renaming (_,_ to _,ⁱ_)
import Linear.Index as I
import Linear.Einsum.Base

open Semiring (Rs s) renaming (Carrier to C)
open import Linear.Sum (Rs s) using (∑ᶠ-cong; ∑-cong; ∑ᶠ-*ˡ; ∑ᶠ-δˡ)
open import Linear.Sum.Base rawSemiring using (∑ᶠ; ∑; δᶠ)
open import NN.Aggregate using (module Sums)

-- The softmax's index map: (h, (i, j)) ↦ (h, i).
gᵃ : ∀ n H → (ι H ⊗ ι n ⊗ ι n) ⇒ⁱ (ι H ⊗ ι n)
gᵃ n H = π₁ⁱ ,ⁱ π₁ⁱ ∘ⁱ π₂ⁱ

-- Its fibre sums are sums over j.
scatter-attn : ∀ n H (f : P (ι H ⊗ ι n ⊗ ι n) → C) h i →
               Linear.Einsum.Base.scatter rawSemiring (gᵃ n H) f (h , i) ≈ ∑ᶠ n (λ j → f (h , i , j))
scatter-attn n H f h i =
  trans (∑ᶠ-cong H (λ h′ → ∑ᶠ-cong n (λ i′ → ∑ᶠ-cong n (λ j → *-assoc (δᶠ h h′) (δᶠ i i′) (f (h′ , i′ , j))))))
  (trans (∑ᶠ-cong H (λ h′ → ∑ᶠ-cong n (λ i′ → sym (∑ᶠ-*ˡ n (δᶠ h h′) _))))
  (trans (∑ᶠ-cong H (λ h′ → sym (∑ᶠ-*ˡ n (δᶠ h h′) _)))
  (trans (∑ᶠ-cong H (λ h′ → *-congˡ (∑ᶠ-cong n (λ i′ → sym (∑ᶠ-*ˡ n (δᶠ i i′) _)))))
  (trans (∑ᶠ-cong H (λ h′ → *-congˡ (∑ᶠ-δˡ n i (λ i′ → ∑ᶠ n (λ j → f (h′ , i′ , j))))))
         (∑ᶠ-δˡ H h (λ h′ → ∑ᶠ n (λ j → f (h′ , i , j))))))))
