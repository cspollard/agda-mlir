{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Derivatives of tensor paths, and why linear maps preserve them.
--
-- Over an ordered Heyting field with a pseudo-ordered lattice and the
-- Archimedean property (agda-reals), fix [l, u] with l < u.  A tensor
-- path is q : A → (X → A) (X the positions); its derivative is taken
-- componentwise:
--
--   DerT q q′   every entry t ↦ q t p has derivative t ↦ q′ t p
--               (agda-reals' uniform IsDerivative on [l, u]).
--
-- Linear maps send differentiable paths to differentiable paths, with
-- the same linear map applied to the derivative.  Every linear map of
-- the linalg semantics is one of
--
--   der-pull    the pullback f* (gather, reindex, broadcast, a window
--               read): q ↦ q ∘ φ, for any function φ of positions.
--               Free: an entry of q ∘ φ is an entry of q.
--   der-lin     any matrix M of constants: q ↦ (x ↦ Σ_p M x p · q p).
--               By the sum rule over the shape (der-∑, induction on the
--               shape) and the product rule with a constant.
--   der-scatter the pushforward f_! (sum over the fibres of φ: reduce
--               by sum, the window scatter scatterᵃ): der-lin at the
--               matrix δ (t , φ z).
--
-- Nothing here depends on how the scalars are computed (the
-- semantics, the signature): these are statements about the field.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
import Data.Real.Abstract.Archimedean as Arch

module Linear.Deriv {c ℓ ℓ₂} (R : Semiring c ℓ)
  {_#_ _<_ : Rel (Semiring.Carrier R) ℓ₂} { -_ : Op₁ (Semiring.Carrier R)}
  (F : IsOrderedHeytingField (Semiring._≈_ R) _#_ (Semiring._+_ R) (Semiring._*_ R) -_
                             (Semiring.0# R) (Semiring.1# R) _<_)
  {_∨_ _∧_ : Op₂ (Semiring.Carrier R)} (L : IsPseudoOrderedLattice (Semiring._≈_ R) _<_ _∨_ _∧_)
  (arch : Arch.IsArchimedean F) (l u : Semiring.Carrier R) (l<u : l < u) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Level using (_⊔_)

open import Linear.Shape using (Shape; Pos; 𝟘; 𝟏; ι; _⊗_; _⊕_)
open import Linear.Prod using (Prod; P; ⌜_⌝)
open import Linear.Sum R using (∑; ∑ᶠ; δ)
import Linear.Einsum.Base (Semiring.rawSemiring R) as E

open Semiring R using (Carrier; _≈_; _+_; _*_; 0#; 1#; trans; +-congʳ; zeroˡ; +-identityˡ)
open import Data.Real.Abstract.Derivative.Base F L using (IsDerivative)
open import Data.Real.Abstract.Derivative.Rules F L
  using (derivative-resp-f′; derivative-const; derivative-+)
open import Data.Real.Abstract.Derivative.BoundFree F L using (derivative-*′)

private
  A = Carrier

-- Derivatives on [l, u].
Der : (A → A) → (A → A) → Set (c ⊔ ℓ₂)
Der = IsDerivative l u

-- Tensor paths, componentwise.
DerT : ∀ {X : Set} → (A → X → A) → (A → X → A) → Set (c ⊔ ℓ₂)
DerT q q′ = ∀ p → Der (λ t → q t p) (λ t → q′ t p)

------------------------------------------------------------------------
-- Pullback

der-pull : ∀ {X Y : Set} (φ : Y → X) {q q′ : A → X → A} → DerT q q′ →
           DerT (λ t y → q t (φ y)) (λ t y → q′ t (φ y))
der-pull φ dq y = dq (φ y)

------------------------------------------------------------------------
-- Finite sums: the sum rule, by induction on the shape

der-∑ᶠ : ∀ n {f f′ : Fin n → A → A} → (∀ i → Der (f i) (f′ i)) →
         Der (λ t → ∑ᶠ n (λ i → f i t)) (λ t → ∑ᶠ n (λ i → f′ i t))
der-∑ᶠ zero    d = derivative-const 0#
der-∑ᶠ (suc n) d = derivative-+ (d zero) (der-∑ᶠ n (λ i → d (suc i)))

der-∑ : ∀ S {f f′ : Pos S → A → A} → (∀ p → Der (f p) (f′ p)) →
        Der (λ t → ∑ S (λ p → f p t)) (λ t → ∑ S (λ p → f′ p t))
der-∑ 𝟘       d = derivative-const 0#
der-∑ 𝟏       d = d tt
der-∑ (ι n)   d = der-∑ᶠ n d
der-∑ (S ⊗ T) d = der-∑ S (λ s → der-∑ T (λ t → d (s , t)))
der-∑ (S ⊕ T) d = derivative-+ (der-∑ S (λ s → d (inj₁ s))) (der-∑ T (λ t → d (inj₂ t)))

------------------------------------------------------------------------
-- Linear maps

-- A constant multiple.
der-scale : ∀ k {f f′ : A → A} → Der f f′ → Der (λ t → k * f t) (λ t → k * f′ t)
der-scale k {f} {f′} Df =
  derivative-resp-f′ (λ t _ → trans (+-congʳ (zeroˡ (f t))) (+-identityˡ (k * f′ t)))
    (derivative-*′ arch l<u (derivative-const k) Df)

-- Any matrix of constants.
der-lin : ∀ S {X : Set} (M : X → Pos S → A) {q q′ : A → Pos S → A} → DerT q q′ →
          DerT (λ t x → ∑ S (λ p → M x p * q t p)) (λ t x → ∑ S (λ p → M x p * q′ t p))
der-lin S M dq x = der-∑ S (λ p → der-scale (M x p) (dq p))

-- The pushforward: the sum over the fibres of φ.
der-scatter : ∀ {Z T : Prod} (φ : P Z → P T) {q q′ : A → P Z → A} → DerT q q′ →
              DerT (λ t → E.scatterᶠ φ (q t)) (λ t → E.scatterᶠ φ (q′ t))
der-scatter {Z} {T} φ = der-lin ⌜ Z ⌝ (λ y z → δ ⌜ T ⌝ y (φ z))
