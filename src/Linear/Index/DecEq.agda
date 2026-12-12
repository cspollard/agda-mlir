{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Syntactic equality of axes and index maps with a common domain,
-- as packed equalities over the codomain (see Syntax.DecEq).
------------------------------------------------------------------------

module Linear.Index.DecEq where

open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Linear.Index using (Prod; Axis; here; left; right; _⇒ⁱ_; unit; ax)
  renaming (_,_ to _,ⁱ_)

eqAxis : ∀ {S n n′} (a : Axis S n) (b : Axis S n′) →
         Maybe (_≡_ {A = Σ ℕ (Axis S)} (n , a) (n′ , b))
eqAxis here      here      = just refl
eqAxis (left a)  (left b)  = eqAxis a b >>= λ { refl → just refl }
eqAxis (right a) (right b) = eqAxis a b >>= λ { refl → just refl }
eqAxis _         _         = nothing

eqIdx : ∀ {S T T′} (f : S ⇒ⁱ T) (g : S ⇒ⁱ T′) →
        Maybe (_≡_ {A = Σ Prod (S ⇒ⁱ_)} (T , f) (T′ , g))
eqIdx unit       unit         = just refl
eqIdx (ax a)     (ax b)       = eqAxis a b >>= λ { refl → just refl }
eqIdx (f ,ⁱ g)   (f′ ,ⁱ g′)   = eqIdx f f′ >>= λ { refl → eqIdx g g′ >>= λ { refl → just refl } }
eqIdx _          _            = nothing
