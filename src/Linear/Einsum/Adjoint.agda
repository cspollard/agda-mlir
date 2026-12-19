{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Gather and scatter are adjoint: for an index map g : Z ⇒ⁱ T (any
-- function φ : P Z → P T will do, see adjˡᶠ), a
-- vector a on T and a weight w on Z,
--
--   ⟨ a , scatter g w ⟩  ≈  ∑_z a (g z) · w z
--
-- (the sum over fibres of g, paired with a, is the sum over Z of w
-- paired with a read through g), and, in a commutative semiring, with
-- the pairing the other way round.  No distinctness of g's results is
-- needed.  This is the heart of the correctness of reverse-mode AD for
-- linalg (AD.Linalg.Lin.Adjoint): the cotangent of an input read through g
-- is a scatter, the adjoint of the gather that reads it.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)

module Linear.Einsum.Adjoint {c ℓ} (R : Semiring c ℓ)
  (*-comm : ∀ x y → Semiring._≈_ R (Semiring._*_ R x y) (Semiring._*_ R y x)) where

open Semiring R hiding (zero)
open import Linear.Sum R
open import Linear.Einsum.Base rawSemiring
open import Linear.Index using (Prod; P; _⇒ⁱ_; ⟦_⟧; ⌜_⌝)
open import Relation.Binary.Reasoning.Setoid setoid

private
  variable
    S T Z : Prod

-- The pairing of two vectors on S.
dotᵛ : ∀ S → Vec S → Vec S → Carrier
dotᵛ S a b = ∑ ⌜ S ⌝ (λ p → a p * b p)

-- ⟨ a , scatterᶠ φ w ⟩ ≈ ∑_z a (φ z) · w z, for any function φ (in
-- particular ⟦ g ⟧ of an index map, or ⟦ f ⟧ᵃ of an affine map with
-- windows).
adjˡᶠ : ∀ (φ : P Z → P T) (a : Vec T) (w : Vec Z) →
        dotᵛ T a (scatterᶠ φ w) ≈ ∑ ⌜ Z ⌝ (λ z → a (φ z) * w z)
adjˡᶠ {Z} {T} φ a w = begin
  ∑ ⌜ T ⌝ (λ t → a t * ∑ ⌜ Z ⌝ (λ z → δ ⌜ T ⌝ t (φ z) * w z))
    ≈⟨ ∑-cong ⌜ T ⌝ (λ t → ∑-*ˡ ⌜ Z ⌝ (a t) _) ⟩
  ∑ ⌜ T ⌝ (λ t → ∑ ⌜ Z ⌝ (λ z → a t * (δ ⌜ T ⌝ t (φ z) * w z)))
    ≈⟨ ∑-comm ⌜ T ⌝ ⌜ Z ⌝ _ ⟩
  ∑ ⌜ Z ⌝ (λ z → ∑ ⌜ T ⌝ (λ t → a t * (δ ⌜ T ⌝ t (φ z) * w z)))
    ≈⟨ ∑-cong ⌜ Z ⌝ inner ⟩
  ∑ ⌜ Z ⌝ (λ z → a (φ z) * w z)  ∎
  where
    inner : ∀ z → ∑ ⌜ T ⌝ (λ t → a t * (δ ⌜ T ⌝ t (φ z) * w z)) ≈ a (φ z) * w z
    inner z = begin
      ∑ ⌜ T ⌝ (λ t → a t * (δ ⌜ T ⌝ t (φ z) * w z))
        ≈⟨ ∑-cong ⌜ T ⌝ (λ t → sym (*-assoc _ _ _)) ⟩
      ∑ ⌜ T ⌝ (λ t → (a t * δ ⌜ T ⌝ t (φ z)) * w z)
        ≈⟨ sym (∑-*ʳ ⌜ T ⌝ (w z) (λ t → a t * δ ⌜ T ⌝ t (φ z))) ⟩
      ∑ ⌜ T ⌝ (λ t → a t * δ ⌜ T ⌝ t (φ z)) * w z
        ≈⟨ *-congʳ (∑-δʳ ⌜ T ⌝ (φ z) a) ⟩
      a (φ z) * w z  ∎

-- ⟨ scatterᶠ φ w , v ⟩ ≈ ∑_z w z · v (φ z)
adjʳᶠ : ∀ (φ : P Z → P T) (w : Vec Z) (v : Vec T) →
        dotᵛ T (scatterᶠ φ w) v ≈ ∑ ⌜ Z ⌝ (λ z → w z * v (φ z))
adjʳᶠ {Z} {T} φ w v = begin
  ∑ ⌜ T ⌝ (λ t → scatterᶠ φ w t * v t)
    ≈⟨ ∑-cong ⌜ T ⌝ (λ t → *-comm _ _) ⟩
  dotᵛ T v (scatterᶠ φ w)
    ≈⟨ adjˡᶠ φ v w ⟩
  ∑ ⌜ Z ⌝ (λ z → v (φ z) * w z)
    ≈⟨ ∑-cong ⌜ Z ⌝ (λ z → *-comm _ _) ⟩
  ∑ ⌜ Z ⌝ (λ z → w z * v (φ z))  ∎

-- The same for an index map g.
adjˡ : ∀ (g : Z ⇒ⁱ T) (a : Vec T) (w : Vec Z) →
       dotᵛ T a (scatter g w) ≈ ∑ ⌜ Z ⌝ (λ z → a (⟦ g ⟧ z) * w z)
adjˡ g = adjˡᶠ ⟦ g ⟧

adjʳ : ∀ (g : Z ⇒ⁱ T) (w : Vec Z) (v : Vec T) →
       dotᵛ T (scatter g w) v ≈ ∑ ⌜ Z ⌝ (λ z → w z * v (⟦ g ⟧ z))
adjʳ g = adjʳᶠ ⟦ g ⟧
