{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Gather and scatter are adjoint: for an index map g : Z ⇒ⁱ T, a
-- vector a on T and a weight w on Z,
--
--   ⟨ a , scatter g w ⟩  ≈  ∑_z a (g z) · w z
--
-- (the sum over fibres of g, paired with a, is the sum over Z of w
-- paired with a read through g), and, in a commutative semiring, with
-- the pairing the other way round.  No distinctness of g's results is
-- needed.  This is the heart of the correctness of reverse-mode AD for
-- linalg (AD.Full.Correct): the cotangent of an input read through g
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

-- ⟨ a , scatter g w ⟩ ≈ ∑_z a (g z) · w z
adjˡ : ∀ (g : Z ⇒ⁱ T) (a : Vec T) (w : Vec Z) →
       dotᵛ T a (scatter g w) ≈ ∑ ⌜ Z ⌝ (λ z → a (⟦ g ⟧ z) * w z)
adjˡ {Z} {T} g a w = begin
  ∑ ⌜ T ⌝ (λ t → a t * ∑ ⌜ Z ⌝ (λ z → δ ⌜ T ⌝ t (⟦ g ⟧ z) * w z))
    ≈⟨ ∑-cong ⌜ T ⌝ (λ t → ∑-*ˡ ⌜ Z ⌝ (a t) _) ⟩
  ∑ ⌜ T ⌝ (λ t → ∑ ⌜ Z ⌝ (λ z → a t * (δ ⌜ T ⌝ t (⟦ g ⟧ z) * w z)))
    ≈⟨ ∑-comm ⌜ T ⌝ ⌜ Z ⌝ _ ⟩
  ∑ ⌜ Z ⌝ (λ z → ∑ ⌜ T ⌝ (λ t → a t * (δ ⌜ T ⌝ t (⟦ g ⟧ z) * w z)))
    ≈⟨ ∑-cong ⌜ Z ⌝ inner ⟩
  ∑ ⌜ Z ⌝ (λ z → a (⟦ g ⟧ z) * w z)  ∎
  where
    inner : ∀ z → ∑ ⌜ T ⌝ (λ t → a t * (δ ⌜ T ⌝ t (⟦ g ⟧ z) * w z)) ≈ a (⟦ g ⟧ z) * w z
    inner z = begin
      ∑ ⌜ T ⌝ (λ t → a t * (δ ⌜ T ⌝ t (⟦ g ⟧ z) * w z))
        ≈⟨ ∑-cong ⌜ T ⌝ (λ t → sym (*-assoc _ _ _)) ⟩
      ∑ ⌜ T ⌝ (λ t → (a t * δ ⌜ T ⌝ t (⟦ g ⟧ z)) * w z)
        ≈⟨ sym (∑-*ʳ ⌜ T ⌝ (w z) (λ t → a t * δ ⌜ T ⌝ t (⟦ g ⟧ z))) ⟩
      ∑ ⌜ T ⌝ (λ t → a t * δ ⌜ T ⌝ t (⟦ g ⟧ z)) * w z
        ≈⟨ *-congʳ (∑-δʳ ⌜ T ⌝ (⟦ g ⟧ z) a) ⟩
      a (⟦ g ⟧ z) * w z  ∎

-- ⟨ scatter g w , v ⟩ ≈ ∑_z w z · v (g z)
adjʳ : ∀ (g : Z ⇒ⁱ T) (w : Vec Z) (v : Vec T) →
       dotᵛ T (scatter g w) v ≈ ∑ ⌜ Z ⌝ (λ z → w z * v (⟦ g ⟧ z))
adjʳ {Z} {T} g w v = begin
  ∑ ⌜ T ⌝ (λ t → scatter g w t * v t)
    ≈⟨ ∑-cong ⌜ T ⌝ (λ t → *-comm _ _) ⟩
  dotᵛ T v (scatter g w)
    ≈⟨ adjˡ g v w ⟩
  ∑ ⌜ Z ⌝ (λ z → v (⟦ g ⟧ z) * w z)
    ≈⟨ ∑-cong ⌜ Z ⌝ (λ z → *-comm _ _) ⟩
  ∑ ⌜ Z ⌝ (λ z → w z * v (⟦ g ⟧ z))  ∎
