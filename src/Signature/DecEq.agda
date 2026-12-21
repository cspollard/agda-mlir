{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Syntactic equality of scalar generators (Arith, Real, Body, Cmp) and
-- of signature sums.
------------------------------------------------------------------------

module Signature.DecEq where

open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Properties as ℕ using ()
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Syntax.Sig using (Sig; _⊕_)
open import Syntax.DecEq using (Dec₂; ⌊_⌋; _≟ˢ_)
open import Signature.Arith using (Arith; add; mul; const)
open import Signature.Real using (Real; sub; div; max; ge; exp; log; sqrt; sin; cos; xori; shrui; shli; remui; uitofp; select; Body)
open import Signature.Cmp using (Cmp; lt; cast)

eq⊕ : ∀ {Σ₁ Σ₂ : Sig} → Dec₂ Σ₁ → Dec₂ Σ₂ → Dec₂ (Σ₁ ⊕ Σ₂)
eq⊕ e₁ e₂ (inj₁ a) (inj₁ b) = e₁ a b >>= λ { refl → just refl }
eq⊕ e₁ e₂ (inj₂ a) (inj₂ b) = e₂ a b >>= λ { refl → just refl }
eq⊕ e₁ e₂ _        _        = nothing

eqArith : Dec₂ Arith
eqArith (add s)     (add t)     = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqArith (mul s)     (mul t)     = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqArith (const s m) (const t n) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → ⌊ m ℕ.≟ n ⌋ >>= λ { refl → just refl } }
eqArith _           _           = nothing

eqReal : Dec₂ Real
eqReal (sub s) (sub t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal (div s) (div t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal (max s) (max t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal (ge s)  (ge t)  = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal (exp s) (exp t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal (log s) (log t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal (sqrt s) (sqrt t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal (sin s) (sin t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal (cos s) (cos t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal (xori s)  (xori t)  = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal (shrui s) (shrui t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal (shli s)  (shli t)  = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal (remui s) (remui t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal (uitofp s t) (uitofp s′ t′) = ⌊ s ≟ˢ s′ ⌋ >>= λ { refl → ⌊ t ≟ˢ t′ ⌋ >>= λ { refl → just refl } }
eqReal (select s) (select t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqReal _       _       = nothing

eqBody : Dec₂ Body
eqBody = eq⊕ eqArith eqReal

eqCmp : Dec₂ Cmp
eqCmp (lt s)     (lt t)       = ⌊ s ≟ˢ t ⌋ >>= λ { refl → just refl }
eqCmp (cast s t) (cast s′ t′) = ⌊ s ≟ˢ s′ ⌋ >>= λ { refl → ⌊ t ≟ˢ t′ ⌋ >>= λ { refl → just refl } }
eqCmp _          _            = nothing
