{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- ℕ-indexed families (points, weights, layers of units; UAT.md §1).
--
--   pick n p q   p and q side by side: p j for j < n, q (j − n) above
--   drop n p     p shifted by n: drop n p j = p (n + j)
--   x ∷ᶠ p       x in front of p: (x ∷ᶠ p) 0 = x, (x ∷ᶠ p) (1 + j) = p j
--
-- with pick-< and pick-+ reading the two halves, and pick-map (a
-- pointwise function commutes with pick).  Used for networks placed
-- side by side (UAT.ReLU.Interval, UAT.Net.Deep).  Not about reals:
-- not for agda-reals (UPSTREAM.md, "Proposals").
------------------------------------------------------------------------

module UAT.Family where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

module _ {a} {A : Set a} where

  infixr 5 _∷ᶠ_

  _∷ᶠ_ : A → (ℕ → A) → ℕ → A
  (x ∷ᶠ p) zero    = x
  (x ∷ᶠ p) (suc j) = p j

  pick : ℕ → (ℕ → A) → (ℕ → A) → ℕ → A
  pick zero    p q j       = q j
  pick (suc n) p q zero    = p 0
  pick (suc n) p q (suc j) = pick n (λ i → p (suc i)) q j

  drop : ℕ → (ℕ → A) → ℕ → A
  drop n p j = p (n ℕ.+ j)

  pick-< : ∀ n p q j → j ℕ.< n → pick n p q j ≡ p j
  pick-< (suc n) p q zero    _         = refl
  pick-< (suc n) p q (suc j) (s≤s j<n) = pick-< n (λ i → p (suc i)) q j j<n

  pick-+ : ∀ n p q i → pick n p q (n ℕ.+ i) ≡ q i
  pick-+ zero    p q i = refl
  pick-+ (suc n) p q i = pick-+ n (λ i → p (suc i)) q i

module _ {a b} {A : Set a} {B : Set b} where

  pick-map : ∀ (g : A → B) n p q j → g (pick n p q j) ≡ pick n (λ i → g (p i)) (λ i → g (q i)) j
  pick-map g zero    p q j       = refl
  pick-map g (suc n) p q zero    = refl
  pick-map g (suc n) p q (suc j) = pick-map g n (λ i → p (suc i)) q j
