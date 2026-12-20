{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Substituting one network for the activation of another (UAT.md,
-- phase 7, step 7): the units of a shallow network N for an activation
-- g are replaced by one shallow σ-network M that approximates g.
--
--   zeroˢ, constˢ c, sumˢ n Ns   the empty network, a constant, the
--                  network with the units of N₀, …, Nₙ₋₁ (⟦sumˢ⟧)
--   subst M N      the σ-network  c₀ + Σⱼ cⱼ · M (wⱼ x + bⱼ)  (⟦subst⟧)
--   subst-err      if M is within ε of g at every unit argument and
--                  Σⱼ ∣ cⱼ ∣ ≤ C, then ∣ ⟦ N ⟧ˢ 1 g t − ⟦ subst M N ⟧ˢ 1 σ t ∣ ≤ C ε
--
-- N ranges over one-dimensional networks (d = 1); a unit's argument is
-- written as in ⟦_⟧ˢ, so that the hypothesis of subst-err is about the
-- very points at which g is evaluated.  σ respects ≈ (for ⟦precomp⟧).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Substitute
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F using (*-mono-≤-nonneg)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣*∣≤; ∣∣≤-resp-≈)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-cong<; Σ--; Σ-*ʳ; Σ-mono<; Σ-∣∣≤; abs)

open import UAT.Base F L using (Point)
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ)
open import UAT.Act.Base F L using (Cong)
open import UAT.Act.Sum F L using (_⊕_; ⟦⊕⟧; precomp; ⟦precomp⟧)
open import UAT.Act.Ridge F L using (scaleˢ; ⟦scaleˢ⟧)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Constants and sums of networks

zeroˢ : Shallow
zeroˢ = record { h = 0 ; w = λ _ _ → 0# ; b = λ _ → 0# ; c = λ _ → 0# ; c₀ = 0# }

constˢ : A → Shallow
constˢ c = record { h = 0 ; w = λ _ _ → 0# ; b = λ _ → 0# ; c = λ _ → 0# ; c₀ = c }

⟦constˢ⟧ : ∀ σ d c x → ⟦ constˢ c ⟧ˢ d σ x ≈ c
⟦constˢ⟧ σ d c x = +-identityʳ c

sumˢ : ℕ → (ℕ → Shallow) → Shallow
sumˢ zero    Ns = zeroˢ
sumˢ (suc n) Ns = sumˢ n Ns ⊕ Ns n

⟦sumˢ⟧ : ∀ σ d n Ns x → ⟦ sumˢ n Ns ⟧ˢ d σ x ≈ (Σ[< n ] λ c → ⟦ Ns c ⟧ˢ d σ x)
⟦sumˢ⟧ σ d zero    Ns x = +-identityˡ 0#
⟦sumˢ⟧ σ d (suc n) Ns x = trans (⟦⊕⟧ σ d (sumˢ n Ns) (Ns n) x) (+-cong (⟦sumˢ⟧ σ d n Ns x) refl)

------------------------------------------------------------------------
-- Substitution

-- unit j of N, with M in place of its activation
unitˢ′ : Shallow → Shallow → ℕ → Shallow
unitˢ′ M N j = scaleˢ (Shallow.c N j) (precomp 1 (λ _ → Shallow.w N j 0) (Shallow.b N j) M)

subst : Shallow → Shallow → Shallow
subst M N = constˢ (Shallow.c₀ N) ⊕ sumˢ (Shallow.h N) (unitˢ′ M N)

-- the argument of unit j at the point t
arg : Shallow → A → ℕ → A
arg N t j = (Σ[< 1 ] λ i → Shallow.w N j i * t) + Shallow.b N j

module _ (σ : Op₁ A) (cσ : Cong σ) where

  ⟦subst⟧ : ∀ M N t → ⟦ subst M N ⟧ˢ 1 σ (λ _ → t) ≈
            (Shallow.c₀ N + (Σ[< Shallow.h N ] λ j → Shallow.c N j * ⟦ M ⟧ˢ 1 σ (λ _ → arg N t j)))
  ⟦subst⟧ M N t =
    trans (⟦⊕⟧ σ 1 (constˢ (Shallow.c₀ N)) (sumˢ (Shallow.h N) (unitˢ′ M N)) (λ _ → t))
    (+-cong (⟦constˢ⟧ σ 1 (Shallow.c₀ N) (λ _ → t))
      (trans (⟦sumˢ⟧ σ 1 (Shallow.h N) (unitˢ′ M N) (λ _ → t))
             (Σ-cong (Shallow.h N) (λ j →
               trans (⟦scaleˢ⟧ σ 1 (Shallow.c N j) (precomp 1 (λ _ → Shallow.w N j 0) (Shallow.b N j) M) (λ _ → t))
                     (*-cong refl (⟦precomp⟧ σ cσ 1 (λ _ → Shallow.w N j 0) (Shallow.b N j) M (λ _ → t)))))))

  subst-err : ∀ (g : A → A) M N t ε C → 0# ≤ ε → (Σ[< Shallow.h N ] λ j → ∣ Shallow.c N j ∣) ≤ C →
              (∀ j → j ℕ.< Shallow.h N → ∣ g (arg N t j) - ⟦ M ⟧ˢ 1 σ (λ _ → arg N t j) ∣ ≤ ε) →
              ∣ ⟦ N ⟧ˢ 1 g (λ _ → t) - ⟦ subst M N ⟧ˢ 1 σ (λ _ → t) ∣ ≤ (C * ε)
  subst-err g M N t ε C 0≤ε sumC bd =
    ≤-trans {_} {(Σ[< Shallow.h N ] λ j → ∣ Shallow.c N j ∣) * ε} {_}
      (∣∣≤-resp-≈ eq (≤-trans {_} {Σ[< Shallow.h N ] abs term} {_} (Σ-∣∣≤ term (Shallow.h N))
         (≤-trans {_} {Σ[< Shallow.h N ] (λ j → ∣ Shallow.c N j ∣ * ε)} {_}
            (Σ-mono< (Shallow.h N) (λ j j<h → ∣*∣≤ {x = Shallow.c N j} {a = ∣ Shallow.c N j ∣} ≤-refl (bd j j<h)))
            (≤-reflexive (Σ-*ʳ ε (λ j → ∣ Shallow.c N j ∣) (Shallow.h N))))))
      (*-mono-≤-nonneg 0≤ε sumC)
    where
    term : ℕ → A
    term j = Shallow.c N j * (g (arg N t j) - ⟦ M ⟧ˢ 1 σ (λ _ → arg N t j))

    eq : (Σ[< Shallow.h N ] term) ≈ (⟦ N ⟧ˢ 1 g (λ _ → t) - ⟦ subst M N ⟧ˢ 1 σ (λ _ → t))
    eq = trans (trans (Σ-cong (Shallow.h N) (λ j → solve 3 (λ c u v → c :* (u :- v) := c :* u :- c :* v) refl
                                                      (Shallow.c N j) (g (arg N t j)) (⟦ M ⟧ˢ 1 σ (λ _ → arg N t j))))
                      (Σ-- (λ j → Shallow.c N j * g (arg N t j)) (λ j → Shallow.c N j * ⟦ M ⟧ˢ 1 σ (λ _ → arg N t j)) (Shallow.h N)))
               (trans (solve 3 (λ c₀ p q → p :- q := (c₀ :+ p) :- (c₀ :+ q)) refl (Shallow.c₀ N) _ _)
                      (+-cong refl (-‿cong (sym (⟦subst⟧ M N t)))))
