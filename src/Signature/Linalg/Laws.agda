{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Laws of the linalg generators, i.e. proven rewrites.
--
-- In every model (no algebra needed), for either combiner c:
--   fusion      reduce c g ∘ map fs b  =  mapReduce c fs g b
--
-- Over lawful semirings (one per scalar type), for sums:
--   reduce-id   reduce sumᶜ id  ≈  id
--   reduce-∘    reduce sumᶜ g ∘ reduce sumᶜ h  ≈  reduce sumᶜ (g ∘ h)
--
-- (sum reduction is functorial: it is (·)_! of Linear.Reindex.)
------------------------------------------------------------------------

module Signature.Linalg.Laws where

open import Algebra.Bundles using (Semiring)
open import Algebra.Bundles.Raw using (RawSemiring)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl)

open import Syntax.Ty
open import Signature.Linalg
open import Signature.Real using (RealOps)
import Linear.Index as I
open I using (Prod; P; _⇒ⁱ_; _∘ⁱ_; idⁱ; ⌜_⌝)

module Raw {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R) where
  open Reference R ops
  open import Syntax.Free Linalg using (gen; _∘_)

  fusion : ∀ s k {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ⁱ T) b .{v w} xs →
           ⟦ gen (reduce s k g {v}) ∘ gen (map s fs b) ⟧ xs ≡ ⟦ gen (mapReduce s k fs g b {w}) ⟧ xs
  fusion s k fs g b xs = refl

module Lawful {c ℓ} (L : Scalar → Semiring c ℓ)
              (ops : RealOps (λ s → Semiring.rawSemiring (L s))) where
  open Reference (λ s → Semiring.rawSemiring (L s)) ops
  open import Syntax.Free Linalg using (gen; _∘_; id)

  module _ (s : Scalar) where
    open Semiring (L s) using (_≈_; refl; sym; trans; reflexive)
    open import Linear.Sum (L s) using (∑-δˡ)
    open import Linear.Lin (L s) using (apply; apply-cong; apply-∘)
    open import Linear.Reindex (L s) using (_!; !-∘; !-resp)

    reduce-id : ∀ {Z} .{v} (x : P Z → _) t → ⟦ gen (reduce s sumᶜ (idⁱ Z) {v}) ⟧ x t ≈ ⟦ id {A = Tsr Z s} ⟧ x t
    reduce-id {Z} x t =
      trans (apply-cong (!-resp (I.⟦⟧-id Z)) x t) (∑-δˡ ⌜ Z ⌝ t x)

    reduce-∘ : ∀ {X Y Z} (h : X ⇒ⁱ Y) (g : Y ⇒ⁱ Z) .{v₁ v₂ v₃} x t →
               ⟦ gen (reduce s sumᶜ g {v₂}) ∘ gen (reduce s sumᶜ h {v₁}) ⟧ x t
                 ≈ ⟦ gen (reduce s sumᶜ (g ∘ⁱ h) {v₃}) ⟧ x t
    reduce-∘ h g x t =
      trans (apply-∘ (I.⟦ g ⟧ !) (I.⟦ h ⟧ !) x t)
     (trans (apply-cong (λ u y → sym (!-∘ I.⟦ h ⟧ I.⟦ g ⟧ u y)) x t)
            (apply-cong (!-resp (λ p → ≡.sym (I.⟦⟧-∘ g h p))) x t))
