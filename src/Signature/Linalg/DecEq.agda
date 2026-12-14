{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Syntactic equality of linalg generators (sound, not complete), for
-- common-subexpression elimination.
------------------------------------------------------------------------

module Signature.Linalg.DecEq where

open import Data.List.Base using (List)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Linear.Index using (Prod)
open import Linear.Index.DecEq using (eqIdx; eqAff)
open import Syntax.DecEq using (Dec₂; ⌊_⌋; _≟ˢ_; _≟ᴾ_; uip-O; strip)
open import Signature.Real using (Body)
open import Signature.DecEq using (eqBody)
open import Signature.Linalg using (Linalg; MapPair; mapPair; mapReducePair; map; reduce; mapReduce; scatterᵃ; Maps; []; _∷_; Comb; sumᶜ; maxᶜ)
open import Syntax.Free.DecEq Body eqBody using (eqF)

eqComb : (c d : Comb) → Maybe (c ≡ d)
eqComb sumᶜ sumᶜ = just refl
eqComb maxᶜ maxᶜ = just refl
eqComb _    _    = nothing

eqMaps : ∀ {Z Ss Ss′} (fs : Maps Z Ss) (gs : Maps Z Ss′) →
         Maybe (_≡_ {A = Σ (List Prod) (Maps Z)} (Ss , fs) (Ss′ , gs))
eqMaps []       []       = just refl
eqMaps (f ∷ fs) (g ∷ gs) = eqAff f g >>= λ { refl → eqMaps fs gs >>= λ { refl → just refl } }
eqMaps _        _        = nothing

eqLinalg : Dec₂ Linalg
eqLinalg (map s {Z} fs b) (map t {Z′} gs b′) =
  ⌊ s ≟ˢ t ⌋ >>= λ { refl → ⌊ Z ≟ᴾ Z′ ⌋ >>= λ { refl → eqMaps fs gs >>= λ { refl →
  eqF b b′ >>= λ e → just (strip uip-O (strip uip-O e)) >>= λ { refl → just refl } } } }
eqLinalg (reduce s c {Z} g) (reduce t d {Z′} g′) =
  ⌊ s ≟ˢ t ⌋ >>= λ { refl → eqComb c d >>= λ { refl → ⌊ Z ≟ᴾ Z′ ⌋ >>= λ { refl →
  eqIdx g g′ >>= λ { refl → just refl } } } }
eqLinalg (mapReduce s c {Z} fs g b) (mapReduce t d {Z′} gs g′ b′) =
  ⌊ s ≟ˢ t ⌋ >>= λ { refl → eqComb c d >>= λ { refl → ⌊ Z ≟ᴾ Z′ ⌋ >>= λ { refl →
  eqMaps fs gs >>= λ { refl → eqIdx g g′ >>= λ { refl →
  eqF b b′ >>= λ e → just (strip uip-O (strip uip-O e)) >>= λ { refl → just refl } } } } } }
eqLinalg (scatterᵃ s {Z} g) (scatterᵃ t {Z′} g′) =
  ⌊ s ≟ˢ t ⌋ >>= λ { refl → ⌊ Z ≟ᴾ Z′ ⌋ >>= λ { refl →
  eqAff g g′ >>= λ { refl → just refl } } }
eqLinalg _ _ = nothing

eqMapPair : Dec₂ MapPair
eqMapPair (mapPair s {Z} fs b) (mapPair t {Z′} gs b′) =
  ⌊ s ≟ˢ t ⌋ >>= λ { refl → ⌊ Z ≟ᴾ Z′ ⌋ >>= λ { refl → eqMaps fs gs >>= λ { refl →
  eqF b b′ >>= λ e → just (strip uip-O (strip uip-O e)) >>= λ { refl → just refl } } } }
eqMapPair (mapReducePair s {Z} {Ss} {T} fs g b) (mapReducePair t {Z′} {Ss′} {T′} gs g′ b′) =
  ⌊ s ≟ˢ t ⌋ >>= λ { refl → ⌊ Z ≟ᴾ Z′ ⌋ >>= λ { refl →
  eqMaps fs gs >>= λ { refl → eqIdx g g′ >>= λ { refl →
  eqF b b′ >>= λ e → just (strip uip-O (strip uip-O e)) >>= λ { refl → just refl } } } } }
eqMapPair _ _ = nothing
