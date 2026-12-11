{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Laws of the linalg generators, i.e. proven rewrites.
--
-- Over raw semirings (no algebra needed):
--   fusion      reduce g ∘ map fs b  =  mapReduce fs g b
--
-- Over lawful semirings (one per scalar type):
--   reduce-id   reduce id  ≈  id
--   reduce-∘    reduce g ∘ reduce h  ≈  reduce (g ∘ h)
--
-- (reduce is functorial: it is (·)_! of Linear.Reindex on index maps.)
------------------------------------------------------------------------

module Signature.Linalg.Laws where

open import Algebra.Bundles using (Semiring)
open import Algebra.Bundles.Raw using (RawSemiring)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl)

open import Syntax.Ty
open import Signature.Linalg
import Linear.Index as I
open I using (Prod; P; _⇒ⁱ_; _∘ⁱ_; idⁱ; ⌜_⌝)

module Raw {c ℓ} (R : Scalar → RawSemiring c ℓ) where
  open Reference R
  open import Syntax.Free Linalg using (gen; _∘_)

  fusion : ∀ s {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ⁱ T) b .{v w} xs →
           ⟦ gen (reduce s g {v}) ∘ gen (map s fs b) ⟧ xs ≡ ⟦ gen (mapReduce s fs g b {w}) ⟧ xs
  fusion s fs g b xs = refl

module Lawful {c ℓ} (L : Scalar → Semiring c ℓ) where
  open Reference (λ s → Semiring.rawSemiring (L s))
  open import Syntax.Free Linalg using (gen; _∘_; id)

  module _ (s : Scalar) where
    open Semiring (L s) using (_≈_; refl; sym; trans; reflexive)
    open import Linear.Sum (L s) using (∑-δˡ)
    open import Linear.Lin (L s) using (apply; apply-cong; apply-∘)
    open import Linear.Reindex (L s) using (_!; !-∘; !-resp)

    reduce-id : ∀ {Z} .{v} (x : P Z → _) t → ⟦ gen (reduce s (idⁱ Z) {v}) ⟧ x t ≈ ⟦ id {A = Tsr Z s} ⟧ x t
    reduce-id {Z} x t =
      trans (apply-cong (!-resp (I.⟦⟧-id Z)) x t) (∑-δˡ ⌜ Z ⌝ t x)

    reduce-∘ : ∀ {X Y Z} (h : X ⇒ⁱ Y) (g : Y ⇒ⁱ Z) .{v₁ v₂ v₃} x t →
               ⟦ gen (reduce s g {v₂}) ∘ gen (reduce s h {v₁}) ⟧ x t
                 ≈ ⟦ gen (reduce s (g ∘ⁱ h) {v₃}) ⟧ x t
    reduce-∘ h g x t =
      trans (apply-∘ (I.⟦ g ⟧ !) (I.⟦ h ⟧ !) x t)
     (trans (apply-cong (λ u y → sym (!-∘ I.⟦ h ⟧ I.⟦ g ⟧ u y)) x t)
            (apply-cong (!-resp (λ p → ≡.sym (I.⟦⟧-∘ g h p))) x t))
