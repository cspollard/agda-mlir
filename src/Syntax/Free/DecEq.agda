{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Syntactic equality of free cartesian morphisms, given it for the
-- generators (sound, not complete: `nothing` means "not known equal").
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.DecEq using (Dec₂; Het₂; ⌊_⌋; _≟ᴼ_; uip-O; strip)

module Syntax.Free.DecEq (Σ : Sig) (eqᴳ : Dec₂ Σ) where

open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Syntax.Ty using (Obj)
open import Syntax.Free Σ

eqF : Dec₂ _⇒_
eqF (id {A}) (id {A′}) = ⌊ A ≟ᴼ A′ ⌋ >>= λ { refl → just refl }
eqF (f ∘ g) (f′ ∘ g′) =
  eqF g g′ >>= λ { refl → eqF f f′ >>= λ e → just (strip uip-O e) >>= λ { refl → just refl } }
eqF (gen s) (gen s′) = eqᴳ s s′ >>= λ { refl → just refl }
eqF (! {A}) (! {A′}) = ⌊ A ≟ᴼ A′ ⌋ >>= λ { refl → just refl }
eqF (π₁ {A} {B}) (π₁ {A′} {B′}) =
  ⌊ A ≟ᴼ A′ ⌋ >>= λ { refl → ⌊ B ≟ᴼ B′ ⌋ >>= λ { refl → just refl } }
eqF (π₂ {A} {B}) (π₂ {A′} {B′}) =
  ⌊ A ≟ᴼ A′ ⌋ >>= λ { refl → ⌊ B ≟ᴼ B′ ⌋ >>= λ { refl → just refl } }
eqF ⟨ f , g ⟩ ⟨ f′ , g′ ⟩ =
  eqF f f′ >>= λ { refl → eqF g g′ >>= λ e → just (strip uip-O e) >>= λ { refl → just refl } }
eqF _ _ = nothing
