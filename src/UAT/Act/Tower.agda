{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Towers of antiderivatives (UAT.md, phase 7, step 7).
--
-- For σ uniformly continuous on [ l , u ] (l < u) and any k there are
-- functions f 0, …, f k with f k = σ and f i′ = f (suc i) on [ l , u ]:
-- f 0 is a k-fold antiderivative of σ.  Built by recursion on k, each
-- step the antiderivative of the previous top (Upstream.Derivative.Primitive,
-- which needs Cauchy completeness); the top is uniformly continuous, being
-- differentiable, and every f i respects ≈, so the next step applies.
--
--   Tower l u σ k    f, with f k ≡ σ, Chain l u k f, ∀ i. Cong (f i),
--                    and IsUniformlyContinuous l u (f 0)
--   tower            such an f for every k
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Tower
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
open import Data.Product.Base using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Derivative.Base F L using (IsDerivative)
open import Data.Real.Abstract.Derivative.Theorems F L using (derivative⇒uc)
open import Upstream.Derivative.Primitive F L using (antiderivative)

open import UAT.Act.Base F L using (Fun; Cong)
open import UAT.Act.DiffEst F L using (Chain)

cons : Fun → (ℕ → Fun) → ℕ → Fun
cons g f zero    = g
cons g f (suc i) = f i

module _ (arch : IsArchimedean) (CC : IsCauchyComplete) (σ : Fun) (cσ : Cong σ)
         {l u : A} (l<u : l < u) (ucσ : IsUniformlyContinuous l u σ) where

  Tower : ℕ → Set _
  Tower k = Σ[ f ∈ (ℕ → Fun) ]
    ((f k ≡ σ) × Chain l u k f × (∀ i → Cong (f i)) × IsUniformlyContinuous l u (f 0))

  tower : ∀ k → Tower k
  tower zero    = (λ _ → σ) , ≡.refl , (λ i ()) , (λ _ → cσ) , ucσ
  tower (suc k) = step (tower k)
    where
    step : Tower k → Tower (suc k)
    step (f , f≡ , ch , cg , ucf) = cons (proj₁ P) f , f≡ , chain′ , cong′ , derivative⇒uc arch l<u (proj₁ (proj₂ P))
      where
      P = antiderivative arch CC l<u ucf

      chain′ : Chain l u (suc k) (cons (proj₁ P) f)
      chain′ zero    _          = proj₁ (proj₂ P)
      chain′ (suc i) (s≤s i<k) = ch i i<k

      cong′ : ∀ i → Cong (cons (proj₁ P) f i)
      cong′ zero    = proj₂ (proj₂ P)
      cong′ (suc i) = cg i
