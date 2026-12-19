{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Series.Base (UPSTREAM.md).
-- Same parameters as the target module.
--
--   Σ-swap         finite double sums commute
--   Σ-cut-length   the cells [T k, T (k+1)) of a monotone grid T that
--                  covers [a, b] split its length: the lengths of the
--                  cuts [a, b) ∩ [T k, T (k+1)) add up to (b − a) ⊔ 0
--   Σ-0*           Σᵢ 0 · x i ≈ 0
--   δ, Σ-δ         the Kronecker delta: Σⱼ<m δ i j · x j ≈ x i for i < m
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Series.Base
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (⊔-cong; x⊓y≤x)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-zero; Σ-+; Σ-cong; Σ-telescope; Σ-split)
open import Upstream.Field.Properties F using (≤⇒-≤0)
open import Upstream.Field.Lattice F L using (cut-⊔0)
open import Upstream.Lattice.Properties L using (x≤y⇒x⊔y≈y; y≤x⇒x⊓y≈y)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

Σ-swap : ∀ (f : ℕ → ℕ → A) m n →
         (Σ[< m ] λ i → Σ[< n ] f i) ≈ (Σ[< n ] λ j → Σ[< m ] λ i → f i j)
Σ-swap f zero    n = sym (Σ-zero n)
Σ-swap f (suc m) n =
  trans (+-cong (Σ-swap f m n) refl) (sym (Σ-+ (λ j → Σ[< m ] λ i → f i j) (f m) n))

Σ-cut-length : ∀ (T : ℕ → A) n {a b} → (∀ k → T k ≤ T (suc k)) → T 0 ≤ a → b ≤ T n →
               (Σ[< n ] λ k → ((b ⊓ T (suc k)) - (a ⊔ T k)) ⊔ 0#) ≈ ((b - a) ⊔ 0#)
Σ-cut-length T n {a} {b} mono T0≤a b≤Tn =
  trans (Σ-cong n (λ k → cut-⊔0 (mono k) a b))
  (trans (Σ-telescope (λ k → G (T k)) n)
  (trans (+-cong Gn (-‿cong G0))
         (solve 1 (λ q → q :- con (+ 0) := q) refl ((b - a) ⊔ 0#))))
  where
  G : A → A
  G x = ((x ⊓ b) - a) ⊔ 0#

  Gn : G (T n) ≈ ((b - a) ⊔ 0#)
  Gn = ⊔-cong (+-cong (y≤x⇒x⊓y≈y b≤Tn) refl) refl

  G0 : G (T 0) ≈ 0#
  G0 = x≤y⇒x⊔y≈y (≤⇒-≤0 (≤-trans (x⊓y≤x (T 0) b) T0≤a))

Σ-0* : ∀ m (x : ℕ → A) → (Σ[< m ] λ i → 0# * x i) ≈ 0#
Σ-0* m x = trans (Σ-cong m (λ i → zeroˡ (x i))) (Σ-zero m)

-- The Kronecker delta: δ i selects coordinate i.
δ : ℕ → ℕ → A
δ zero    zero    = 1#
δ zero    (suc j) = 0#
δ (suc i) zero    = 0#
δ (suc i) (suc j) = δ i j

Σ-δ : ∀ m i (x : ℕ → A) → i ℕ.< m → (Σ[< m ] λ j → δ i j * x j) ≈ x i
Σ-δ (suc m) zero    x _ =
  trans (Σ-split (λ j → δ 0 j * x j) 1 m)
  (trans (+-cong (trans (+-identityˡ _) (*-identityˡ (x 0))) (Σ-0* m (λ j → x (suc j))))
         (+-identityʳ (x 0)))
Σ-δ (suc m) (suc i) x (s≤s i<m) =
  trans (Σ-split (λ j → δ (suc i) j * x j) 1 m)
  (trans (+-cong (trans (+-identityˡ _) (zeroˡ (x 0))) (Σ-δ m i (λ j → x (suc j)) i<m))
         (+-identityˡ (x (suc i))))
