{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The convention of the derivative of a max reduction y = max_g x at a
-- tie: the entries of a fibre equal to its maximum share the
-- derivative equally.  Entry z gets
--
--   share z = [x z ≥ y (g z)] / (n (g z) ⊔ 1),
--   n o     = Σ_{z : g z = o} [x z ≥ y o]        (the number of them)
--
-- so the tangent is Σ_{g z = o} share z · v z.  Where the tied entries
-- are one function of the inputs this is its derivative
-- (AD.Full.Deriv.Max).  The ⊔ 1 changes nothing when some entry
-- reaches the maximum; it keeps the division defined otherwise.
------------------------------------------------------------------------

open import Algebra.Bundles using (RawSemiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)

module AD.Share {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R) where

open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong; cong₂)

open import Linear.Index using (P; _⇒ⁱ_)
import Linear.Index as I
open import Signature.Linalg using (module Reference; sumᶜ)
open import Signature.Linalg.Pointwise R ops using (combine-resp)
open import Semantics.Reference R using (Car; fromℕ)
open Reference R ops using (combine)

private
  module O = RealOps ops

module _ (s : Scalar) {Z T} (g : Z ⇒ⁱ T) where

  tied : (P Z → Car s) → (P T → Car s) → P Z → Car s
  tied x y z = O._≥ᶜ_ s (x z) (y (I.⟦ g ⟧ z))

  count : (P Z → Car s) → (P T → Car s) → P T → Car s
  count x y = combine s sumᶜ g (tied x y)

  share : (P Z → Car s) → (P T → Car s) → P Z → Car s
  share x y z = O._÷_ s (tied x y z) (O._⊔_ s (count x y (I.⟦ g ⟧ z)) (fromℕ s 1))

  share-cong : ∀ {x x′ y y′} → (∀ z → x z ≡ x′ z) → (∀ o → y o ≡ y′ o) →
               ∀ z → share x y z ≡ share x′ y′ z
  share-cong {x} {x′} {y} {y′} ex ey z =
    cong₂ (λ a b → O._÷_ s a (O._⊔_ s b (fromℕ s 1))) (tied≡ z)
      (combine-resp s sumᶜ g tied≡ (I.⟦ g ⟧ z))
    where
    tied≡ : ∀ z → tied x y z ≡ tied x′ y′ z
    tied≡ z = cong₂ (O._≥ᶜ_ s) (ex z) (ey (I.⟦ g ⟧ z))
