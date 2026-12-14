{-# OPTIONS --without-K --safe #-}

-- Spike 0b: D⃗ from Syntax.Free.Universal with target Σ_Body L.
open import Algebra.Bundles.Raw using (RawSemiring)
open import Syntax.Ty
open import Signature.Real using (Body; RealOps)
import Syntax.Free Body as FB

module Univ {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R)
  (zeroTen : ∀ P s → 𝟙 FB.⇒ ‵ tensor P s) where

open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂; subst₂; sym)
open import BodyL R ops zeroTen
import Syntax.Free.Universal Body SLCC ‵_ as U

-- The object map of Universal into Σ_Body L is the identity.
⟦⟧ₒ-id : ∀ A → U.⟦ A ⟧ₒ ≡ A
⟦⟧ₒ-id 𝟙       = refl
⟦⟧ₒ-id (‵ t)   = refl
⟦⟧ₒ-id (A × B) = cong₂ _×_ (⟦⟧ₒ-id A) (⟦⟧ₒ-id B)

Dgen : U.Gens
Dgen {A} {B} σ = subst₂ Hom (sym (⟦⟧ₒ-id A)) (sym (⟦⟧ₒ-id B)) (FB.gen σ ,ˡ Dᴸ σ)

open U.Interpret Dgen using () renaming (⟦_⟧ to D⃗; ⟦⟧-unique to D⃗-unique)
