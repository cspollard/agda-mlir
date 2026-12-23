{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Syntactic equality of free cartesian morphisms, given it for the
-- generators (sound, not complete: `nothing` means "not known equal").
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.DecEq using (Dec₂; agreed; yes!; unpack; ⌊_⌋; _≟ᴼ_)

module Syntax.Free.DecEq (Σ : Sig) (eqᴳ : Dec₂ Σ) where

open import Data.Product.Base using (_,_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂)

open import Syntax.Ty using (Obj)
open import Syntax.Free Σ

eqF : Dec₂ _⇒_
eqF (id {A}) (id {A′}) = ⌊ A ≟ᴼ A′ ⌋ >>= λ { refl → yes! }
eqF (f ∘ g) (f′ ∘ g′) =
  eqF g g′ >>= λ { (agreed refl refl p) → eqF f f′ >>= λ { (agreed _ refl q) →
  just (agreed refl refl (cong₂ (λ h k → _ , _ , h ∘ k) (unpack q) (unpack p))) } }
eqF (gen s) (gen s′) =
  eqᴳ s s′ >>= λ { (agreed refl refl e) → just (agreed refl refl (cong (λ (A , B , x) → A , B , gen x) e)) }
eqF (! {A}) (! {A′}) = ⌊ A ≟ᴼ A′ ⌋ >>= λ { refl → yes! }
eqF (π₁ {A} {B}) (π₁ {A′} {B′}) =
  ⌊ A ≟ᴼ A′ ⌋ >>= λ { refl → ⌊ B ≟ᴼ B′ ⌋ >>= λ { refl → yes! } }
eqF (π₂ {A} {B}) (π₂ {A′} {B′}) =
  ⌊ A ≟ᴼ A′ ⌋ >>= λ { refl → ⌊ B ≟ᴼ B′ ⌋ >>= λ { refl → yes! } }
eqF ⟨ f , g ⟩ ⟨ f′ , g′ ⟩ =
  eqF f f′ >>= λ { (agreed refl refl p) → eqF g g′ >>= λ { (agreed _ refl q) →
  just (agreed refl refl (cong₂ (λ h k → _ , _ , ⟨ h , k ⟩) (unpack p) (unpack q))) } }
eqF _ _ = nothing
