{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The axioms of LinalgTh (Signature.Linalg.Theory) hold in the
-- reference semantics, over every raw semiring, for the pointwise
-- equality ≋ (Signature.Linalg.Pointwise); hence so does equality in the
-- quotient (`resp-≈`: f ≈ g in the quotient sends ≋-related inputs to
-- ≋-related outputs).
--
-- fusion holds on the nose, mfusion only entry by entry: composing
-- index maps agrees with composing their meanings pointwise.
------------------------------------------------------------------------

open import Algebra.Bundles.Raw using (RawSemiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)

module Signature.Linalg.Theory.Sound {c ℓ} (Rg : Scalar → RawSemiring c ℓ) (ops : RealOps Rg) where

open import Data.List.Base using (_++_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)

open import Syntax.Ty
open import Linear.Index.Affine using (⟦⟧-∘ᵃⁱ; ⟦_⟧ᵃ)
import Linear.Index as I
open import Linear.Index using (_⇒ⁱ_)
open import Signature.Linalg
open import Signature.Linalg.MapFuse.Base
open import Signature.Linalg.Theory
open import Syntax.Free Linalg using (_⇒_; gen)
open import Linear.Index.Affine using (_⇒ᵃ_)

open Reference Rg ops
open import Signature.Linalg.Pointwise Rg ops

gather-precomp : ∀ {s Z₁ Z₂ Gs} (gs : Maps Z₁ Gs) (f : Z₂ ⇒ⁱ Z₁) (xs : ⟦ Ins Gs s ⟧ₒ) z →
                 gatherAll (precomp gs f) xs z ≡ gatherAll gs xs (I.⟦ f ⟧ z)
gather-precomp []       f _        z = refl
gather-precomp (g ∷ gs) f (x , xs) z = cong₂ _,_ (cong x (⟦⟧-∘ᵃⁱ g f z)) (gather-precomp gs f xs z)

gather-L : ∀ {s Z Gs Fs} (gs : Maps Z Gs) (fs : Maps Z Fs) (a : ⟦ Ins Gs s ⟧ₒ) (b : ⟦ Ins Fs s ⟧ₒ) z →
           Ar.⟦ L s Gs Fs ⟧ (gatherAll (gs ++ᵐ fs) (⟦ append s Gs Fs ⟧ (a , b)) z) ≡ gatherAll gs a z
gather-L []       fs _       b z = refl
gather-L (g ∷ gs) fs (x , a) b z = cong (x (⟦ g ⟧ᵃ z) ,_) (gather-L gs fs a b z)

gather-R : ∀ {s Z Gs Fs} (gs : Maps Z Gs) (fs : Maps Z Fs) (a : ⟦ Ins Gs s ⟧ₒ) (b : ⟦ Ins Fs s ⟧ₒ) z →
           Ar.⟦ R s Gs Fs ⟧ (gatherAll (gs ++ᵐ fs) (⟦ append s Gs Fs ⟧ (a , b)) z) ≡ gatherAll fs b z
gather-R []       fs _       b z = refl
gather-R (g ∷ gs) fs (x , a) b z = gather-R gs fs a b z

-- The fused map and the composite agree entry by entry.
mfusion-sound : ∀ {Z₁ Z₂ Gs Fs X} s (f : Z₂ ⇒ᵃ Z₁) (p : Z₂ ⇒ⁱ Z₁) (e : ∀ z → I.⟦ p ⟧ z ≡ ⟦ f ⟧ᵃ z)
                  (fs : Maps Z₂ Fs) b₂ (gs : Maps Z₁ Gs) b₁ (h : X ⇒ Ins Gs s) (rest : X ⇒ Ins Fs s) x →
                ⟦ fused s p fs b₂ gs b₁ h rest ⟧ x ≋⟨ ‵ tensor Z₂ s ⟩ ⟦ unfused s f fs b₂ gs b₁ h rest ⟧ x
mfusion-sound s f p e fs b₂ gs b₁ h rest x = λ z →
  cong Ar.⟦ b₂ ⟧ (cong₂ _,_
    (cong Ar.⟦ b₁ ⟧ (trans (gather-L (precomp gs p) fs (⟦ h ⟧ x) (⟦ rest ⟧ x) z)
                    (trans (gather-precomp gs p (⟦ h ⟧ x) z)
                           (cong (gatherAll gs (⟦ h ⟧ x)) (e z)))))
    (gather-R (precomp gs p) fs (⟦ h ⟧ x) (⟦ rest ⟧ x) z))

th-sound : ∀ {A B} {f g : A ⇒ B} → LinalgTh f g → ∀ {x y} → x ≋⟨ A ⟩ y → ⟦ f ⟧ x ≋⟨ B ⟩ ⟦ g ⟧ y
th-sound (fusion s k fs g b {v} {w}) e = gen-resp (mapReduce s k fs g b {w}) e
th-sound (mfusion {s} {Z₂ = Z₂} f (p , e) fs b₂ gs b₁ h rest) {x} {y} ex =
  ≋-trans (‵ tensor Z₂ s) (⟦⟧-resp (unfused s f fs b₂ gs b₁ h rest) ex)
          (≋-sym (‵ tensor Z₂ s) (mfusion-sound s f p e fs b₂ gs b₁ h rest y))

-- Equality in the quotient by LinalgTh respects ≋.
open Respects LinalgTh th-sound public using (resp-≈)
