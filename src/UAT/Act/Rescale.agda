{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Affine images of activations (UAT.md, phase 7, step 9).
--
--   rescale-uat   Cong σ, τ x ≈ a σ(c x) + e with a α ≈ 1 and c κ ≈ 1:
--                 Shallow-UAT σ d l u → Shallow-UAT τ d l u
--
-- A σ-network N is turned into a τ-network with the same values: the
-- input weights and biases are multiplied by κ = c⁻¹, so that c times
-- the new pre-activation is the old one, the output weights by α = a⁻¹,
-- and the constant e that each τ-unit carries is cancelled in the output
-- bias.  tanh x = 2 s(2x) − 1 from the logistic function s is the use
-- (UAT.Act.Logistic).  The inverses are passed as numbers with their
-- defining equations, so no apartness proof is needed here.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Rescale
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-+; Σ-*ˡ)

open import UAT.Base F L
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ)
open import UAT.Act.Base F L using (Shallow-UAT; Cong)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

-- τ is an affine image of σ: τ x = a σ(c x) + e
AffineImage : (σ τ : Op₁ A) (a c e : A) → Set _
AffineImage σ τ a c e = ∀ x → τ x ≈ ((a * σ (c * x)) + e)

module _ (σ τ : Op₁ A) (cσ : Cong σ) (a c e α κ : A)
         (T : AffineImage σ τ a c e) (aα : (a * α) ≈ 1#) (cκ : (c * κ) ≈ 1#) where

  rescale-net : Shallow → Shallow
  rescale-net N = record
    { h  = Shallow.h N
    ; w  = λ j i → κ * Shallow.w N j i
    ; b  = λ j → κ * Shallow.b N j
    ; c  = λ j → α * Shallow.c N j
    ; c₀ = Shallow.c₀ N - ((α * e) * (Σ[< Shallow.h N ] Shallow.c N))
    }

  private
    -- the argument of unit j, before and after
    arg′ : Shallow → ℕ → ℕ → Point → A
    arg′ N d j x = (Σ[< d ] λ i → (κ * Shallow.w N j i) * x i) + (κ * Shallow.b N j)

    arg : Shallow → ℕ → ℕ → Point → A
    arg N d j x = (Σ[< d ] λ i → Shallow.w N j i * x i) + Shallow.b N j

    arg′≈ : ∀ N d j x → arg′ N d j x ≈ (κ * arg N d j x)
    arg′≈ N d j x =
      trans (+-cong (trans (Σ-cong d (λ i → *-assoc κ (Shallow.w N j i) (x i)))
                           (Σ-*ˡ κ (λ i → Shallow.w N j i * x i) d)) refl)
            (sym (distribˡ κ _ _))

    c-arg′ : ∀ N d j x → (c * arg′ N d j x) ≈ arg N d j x
    c-arg′ N d j x =
      trans (*-cong refl (arg′≈ N d j x))
      (trans (sym (*-assoc c κ _))
             (trans (*-cong cκ refl) (*-identityˡ _)))

    αa : (α * a) ≈ 1#
    αa = trans (*-comm α a) aα

    unit≈ : ∀ N d j x → ((α * Shallow.c N j) * τ (arg′ N d j x))
                        ≈ ((Shallow.c N j * σ (arg N d j x)) + ((α * e) * Shallow.c N j))
    unit≈ N d j x =
      trans (*-cong refl (trans (T _) (+-cong (*-cong refl (cσ (c-arg′ N d j x))) refl)))
      (trans (solve 5 (λ α cj a s e → (α :* cj) :* (a :* s :+ e)
                                      := ((α :* a) :* cj) :* s :+ (α :* e) :* cj)
                      refl α (Shallow.c N j) a (σ (arg N d j x)) e)
             (+-cong (trans (*-cong (trans (*-cong αa refl) (*-identityˡ _)) refl) refl) refl))

  ⟦rescale⟧ : ∀ N d x → ⟦ rescale-net N ⟧ˢ d τ x ≈ ⟦ N ⟧ˢ d σ x
  ⟦rescale⟧ N d x =
    trans (+-cong refl (Σ-cong< (Shallow.h N) (λ j _ → unit≈ N d j x)))
    (trans (+-cong refl (Σ-+ (λ j → Shallow.c N j * σ (arg N d j x))
                             (λ j → (α * e) * Shallow.c N j) (Shallow.h N)))
    (trans (+-cong refl (+-cong refl (Σ-*ˡ (α * e) (Shallow.c N) (Shallow.h N))))
           (solve 4 (λ c₀ k s m → (c₀ :- k :* s) :+ (m :+ k :* s) := c₀ :+ m)
                    refl (Shallow.c₀ N) (α * e) (Σ[< Shallow.h N ] Shallow.c N)
                    (Σ[< Shallow.h N ] λ j → Shallow.c N j * σ (arg N d j x)))))

  rescale-uat : ∀ d {l u} → Shallow-UAT σ d l u → Shallow-UAT τ d l u
  rescale-uat d U f uc n =
    rescale-net (proj₁ (U f uc n)) ,
    λ x x∈ → ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (⟦rescale⟧ (proj₁ (U f uc n)) d x))))
                        (proj₂ (U f uc n) x x∈)
