{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Shallow networks: sums and ridge precomposition (UAT.md, phase 7,
-- step 5).
--
--   N ⊕ M          the network with the units of N and then those of M
--                  (UAT.Family's pick); ⟦⊕⟧: its semantics is the sum
--   lin d w x      the form Σᵢ<d wᵢ·xᵢ
--   precomp d w β N   a one-dimensional network N after the map
--                  x ↦ w · x + β: weights scaled by w, biases shifted;
--                  ⟦precomp⟧: ⟦ precomp d w β N ⟧ˢ d σ x ≈
--                  ⟦ N ⟧ˢ 1 σ (w · x + β), for σ respecting ≈
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Sum
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-cong<; Σ-split; Σ-*ˡ; Σ-+)

open import UAT.Base F L using (Point)
open import UAT.Family using (pick; pick-<; pick-+)
open import UAT.Act.Base F L using (Cong)
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

≡⇒≈ : ∀ {x y} → x ≡ y → x ≈ y
≡⇒≈ ≡.refl = refl

------------------------------------------------------------------------
-- Sums of networks

infixl 6 _⊕_

_⊕_ : Shallow → Shallow → Shallow
N ⊕ M = record
  { h  = Shallow.h N ℕ.+ Shallow.h M
  ; w  = pick (Shallow.h N) (Shallow.w N) (Shallow.w M)
  ; b  = pick (Shallow.h N) (Shallow.b N) (Shallow.b M)
  ; c  = pick (Shallow.h N) (Shallow.c N) (Shallow.c M)
  ; c₀ = Shallow.c₀ N + Shallow.c₀ M
  }

-- one hidden unit
unitˢ : Op₁ A → ℕ → (ℕ → A) → A → A → Point → A
unitˢ σ d wj bj cj x = cj * σ ((Σ[< d ] λ i → wj i * x i) + bj)

unit-≡ : ∀ σ d {w w′ b b′ c c′} x → w ≡ w′ → b ≡ b′ → c ≡ c′ →
         unitˢ σ d w b c x ≡ unitˢ σ d w′ b′ c′ x
unit-≡ σ d x ≡.refl ≡.refl ≡.refl = ≡.refl

⟦⊕⟧ : ∀ σ d N M x → ⟦ N ⊕ M ⟧ˢ d σ x ≈ (⟦ N ⟧ˢ d σ x + ⟦ M ⟧ˢ d σ x)
⟦⊕⟧ σ d N M x =
  trans (+-cong refl (Σ-split _ hN hM))
  (trans (+-cong refl (+-cong (Σ-cong< hN left) (Σ-cong hM right)))
         (solve 4 (λ p q s t → (p :+ q) :+ (s :+ t) := (p :+ s) :+ (q :+ t)) refl
                  (Shallow.c₀ N) (Shallow.c₀ M) (Σ[< hN ] _) (Σ[< hM ] _)))
  where
  hN = Shallow.h N
  hM = Shallow.h M

  left : ∀ j → j ℕ.< hN →
         unitˢ σ d (pick hN (Shallow.w N) (Shallow.w M) j) (pick hN (Shallow.b N) (Shallow.b M) j)
                   (pick hN (Shallow.c N) (Shallow.c M) j) x
         ≈ unitˢ σ d (Shallow.w N j) (Shallow.b N j) (Shallow.c N j) x
  left j j<hN = ≡⇒≈ (unit-≡ σ d x (pick-< hN (Shallow.w N) (Shallow.w M) j j<hN)
                                  (pick-< hN (Shallow.b N) (Shallow.b M) j j<hN)
                                  (pick-< hN (Shallow.c N) (Shallow.c M) j j<hN))

  right : ∀ j → unitˢ σ d (pick hN (Shallow.w N) (Shallow.w M) (hN ℕ.+ j))
                          (pick hN (Shallow.b N) (Shallow.b M) (hN ℕ.+ j))
                          (pick hN (Shallow.c N) (Shallow.c M) (hN ℕ.+ j)) x
          ≈ unitˢ σ d (Shallow.w M j) (Shallow.b M j) (Shallow.c M j) x
  right j = ≡⇒≈ (unit-≡ σ d x (pick-+ hN (Shallow.w N) (Shallow.w M) j)
                              (pick-+ hN (Shallow.b N) (Shallow.b M) j)
                              (pick-+ hN (Shallow.c N) (Shallow.c M) j))

------------------------------------------------------------------------
-- Ridge precomposition

-- the affine form w · x + β
lin : ℕ → (ℕ → A) → Point → A
lin d w x = Σ[< d ] λ i → w i * x i

-- A one-dimensional network, after the affine map x ↦ w · x + β.
precomp : ℕ → (ℕ → A) → A → Shallow → Shallow
precomp d w β N = record
  { h  = Shallow.h N
  ; w  = λ j i → Shallow.w N j 0 * w i
  ; b  = λ j → (Shallow.w N j 0 * β) + Shallow.b N j
  ; c  = Shallow.c N
  ; c₀ = Shallow.c₀ N
  }

⟦precomp⟧ : ∀ σ → Cong σ → ∀ d w β N x →
            ⟦ precomp d w β N ⟧ˢ d σ x ≈ ⟦ N ⟧ˢ 1 σ (λ _ → lin d w x + β)
⟦precomp⟧ σ cσ d w β N x =
  +-cong refl (Σ-cong< (Shallow.h N) (λ j _ → *-cong refl (cσ (arg j))))
  where
  arg : ∀ j → ((Σ[< d ] λ i → (Shallow.w N j 0 * w i) * x i) + ((Shallow.w N j 0 * β) + Shallow.b N j))
              ≈ ((Σ[< 1 ] λ i → Shallow.w N j i * (lin d w x + β)) + Shallow.b N j)
  arg j = trans (+-cong (trans (Σ-cong d (λ i → *-assoc (Shallow.w N j 0) (w i) (x i)))
                               (Σ-*ˡ (Shallow.w N j 0) (λ i → w i * x i) d))
                        refl)
                (solve 4 (λ a s β b → a :* s :+ (a :* β :+ b) := (con (+ 0) :+ a :* (s :+ β)) :+ b) refl
                         (Shallow.w N j 0) (lin d w x) β (Shallow.b N j))
