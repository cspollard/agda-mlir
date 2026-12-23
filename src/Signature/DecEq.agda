{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Syntactic equality of scalar generators (Arith, Real, Body, Cmp) and
-- of signature sums.
------------------------------------------------------------------------

module Signature.DecEq where

open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Properties as ℕ using ()
open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using () renaming (ℕ to ℕ₀)
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Decidable.Core using (Dec; _because_)
open import Relation.Nullary.Reflects using (invert)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)

open import Syntax.Sig using (Sig; _⊕_)
open import Syntax.DecEq using (Dec₂; Same; agreed; yes!; ⌊_⌋; _≟ˢ_)
open import Signature.Arith using (Arith; add; mul; const)
open import Signature.Real using (Real; sub; div; max; ge; exp; log; sqrt; sin; cos; xori; shrui; shli; remui; uitofp; select; Body)
open import Signature.Cmp using (Cmp; lt; cast)

eq⊕ : ∀ {Σ₁ Σ₂ : Sig} → Dec₂ Σ₁ → Dec₂ Σ₂ → Dec₂ (Σ₁ ⊕ Σ₂)
eq⊕ e₁ e₂ (inj₁ a) (inj₁ b) =
  e₁ a b >>= λ { (agreed refl refl e) → just (agreed refl refl (cong (λ (A , B , x) → A , B , inj₁ x) e)) }
eq⊕ e₁ e₂ (inj₂ a) (inj₂ b) =
  e₂ a b >>= λ { (agreed refl refl e) → just (agreed refl refl (cong (λ (A , B , x) → A , B , inj₂ x) e)) }
eq⊕ e₁ e₂ _        _        = nothing

-- Literals are compared as booleans (`does`); the proof that they are
-- equal is built from `proof` and left unevaluated.
private
  eqLit : ∀ s {m n : ℕ₀} → Dec (m ≡ n) → Maybe (Same Arith (const s m) (const s n))
  eqLit s (true  because r) = just (agreed refl refl (cong (λ k → _ , _ , const s k) (invert r)))
  eqLit s (false because _) = nothing

eqArith : Dec₂ Arith
eqArith (add s)     (add t)     = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqArith (mul s)     (mul t)     = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqArith (const s m) (const t n) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → eqLit s (m ℕ.≟ n) }
eqArith _           _           = nothing

eqReal : Dec₂ Real
eqReal (sub s) (sub t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal (div s) (div t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal (max s) (max t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal (ge s)  (ge t)  = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal (exp s) (exp t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal (log s) (log t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal (sqrt s) (sqrt t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal (sin s) (sin t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal (cos s) (cos t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal (xori s)  (xori t)  = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal (shrui s) (shrui t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal (shli s)  (shli t)  = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal (remui s) (remui t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal (uitofp s t) (uitofp s′ t′) = ⌊ s ≟ˢ s′ ⌋ >>= λ { refl → ⌊ t ≟ˢ t′ ⌋ >>= λ { refl → yes! } }
eqReal (select s) (select t) = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqReal _       _       = nothing

eqBody : Dec₂ Body
eqBody = eq⊕ eqArith eqReal

eqCmp : Dec₂ Cmp
eqCmp (lt s)     (lt t)       = ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! }
eqCmp (cast s t) (cast s′ t′) = ⌊ s ≟ˢ s′ ⌋ >>= λ { refl → ⌊ t ≟ˢ t′ ⌋ >>= λ { refl → yes! } }
eqCmp _          _            = nothing
