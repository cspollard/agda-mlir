{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Decidable equality of the index types: Scalar, Prod, Ty, Obj, and
-- so (Hedberg) uniqueness of their identity proofs.
--
-- Comparing values of indexed families (generators, morphisms, index
-- maps) without K uses packed equalities: the decision procedures
-- compare values with independent indices and return an equality of
-- (index , value) pairs, so matching refl on it only solves variables.
-- Where the indices are already known equal, `strip` drops them using
-- UIP for the index type.
------------------------------------------------------------------------

module Syntax.DecEq where

infix 4 _≟ˢ_ _≟ᴾ_ _≟ᵀ_ _≟ᴼ_

open import Axiom.UniquenessOfIdentityProofs using (UIP; module Decidable⇒UIP)
open import Data.Nat.Base using (ℕ; suc)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (Σ; _,_)
open import Data.Product.Properties using (,-injectiveʳ-UIP)
open import Function.Base using (_∘_; _∋_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (yes; no; map′)
import Relation.Nullary.Decidable.Core

open import Linear.Prod using (Prod; 𝟏; ι; _⊗_)
open import Syntax.Ty using (Scalar; i1; i32; i64; index; f32; f64; Ty; scalar; tensor; Obj; 𝟙; ‵_; _×_)

------------------------------------------------------------------------
-- Scalar, through ℕ.

private
  code : Scalar → ℕ
  code i1 = 0 ; code i32 = 1 ; code i64 = 2 ; code index = 3 ; code f32 = 4 ; code f64 = 5

  decode : ℕ → Scalar
  decode 0 = i1 ; decode 1 = i32 ; decode 2 = i64 ; decode 3 = index ; decode 4 = f32
  decode _ = f64

  decode-code : ∀ s → decode (code s) ≡ s
  decode-code i1 = refl ; decode-code i32 = refl ; decode-code i64 = refl
  decode-code index = refl ; decode-code f32 = refl ; decode-code f64 = refl

_≟ˢ_ : DecidableEquality Scalar
s ≟ˢ t = map′ (λ e → trans′ (sym′ (decode-code s)) (trans′ (cong decode e) (decode-code t)))
              (cong code) (code s ℕ.≟ code t)
  where
  sym′ : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym′ refl = refl
  trans′ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans′ refl e = e

------------------------------------------------------------------------
-- Prod, Ty, Obj.

private
  ι-inj : ∀ {m n} → ι m ≡ ι n → m ≡ n
  ι-inj refl = refl
  ⊗-injˡ : ∀ {a b c d} → a ⊗ b ≡ c ⊗ d → a ≡ c
  ⊗-injˡ refl = refl
  ⊗-injʳ : ∀ {a b c d} → a ⊗ b ≡ c ⊗ d → b ≡ d
  ⊗-injʳ refl = refl

_≟ᴾ_ : DecidableEquality Prod
𝟏       ≟ᴾ 𝟏       = yes refl
ι m     ≟ᴾ ι n     = map′ (cong ι) ι-inj (m ℕ.≟ n)
(a ⊗ b) ≟ᴾ (c ⊗ d) = both (a ≟ᴾ c) (b ≟ᴾ d)
  where
  both : _ → _ → _
  both (yes refl) (yes refl) = yes refl
  both (no ¬p)    _          = no (¬p ∘ ⊗-injˡ)
  both (yes _)    (no ¬q)    = no (¬q ∘ ⊗-injʳ)
𝟏       ≟ᴾ ι _     = no λ ()
𝟏       ≟ᴾ (_ ⊗ _) = no λ ()
ι _     ≟ᴾ 𝟏       = no λ ()
ι _     ≟ᴾ (_ ⊗ _) = no λ ()
(_ ⊗ _) ≟ᴾ 𝟏       = no λ ()
(_ ⊗ _) ≟ᴾ ι _     = no λ ()

private
  scalar-inj : ∀ {s t} → scalar s ≡ scalar t → s ≡ t
  scalar-inj refl = refl
  tensor-injˡ : ∀ {P Q s t} → tensor P s ≡ tensor Q t → P ≡ Q
  tensor-injˡ refl = refl
  tensor-injʳ : ∀ {P Q s t} → tensor P s ≡ tensor Q t → s ≡ t
  tensor-injʳ refl = refl

_≟ᵀ_ : DecidableEquality Ty
scalar s   ≟ᵀ scalar t   = map′ (cong scalar) scalar-inj (s ≟ˢ t)
tensor P s ≟ᵀ tensor Q t = both (P ≟ᴾ Q) (s ≟ˢ t)
  where
  both : _ → _ → _
  both (yes refl) (yes refl) = yes refl
  both (no ¬p)    _          = no (¬p ∘ tensor-injˡ)
  both (yes _)    (no ¬q)    = no (¬q ∘ tensor-injʳ)
scalar _   ≟ᵀ tensor _ _ = no λ ()
tensor _ _ ≟ᵀ scalar _   = no λ ()

private
  ‵-inj : ∀ {s t : Ty} → _≡_ {A = Obj} (‵ s) (‵ t) → s ≡ t
  ‵-inj refl = refl
  ×-injˡ : ∀ {a b c d} → a × b ≡ c × d → a ≡ c
  ×-injˡ refl = refl
  ×-injʳ : ∀ {a b c d} → a × b ≡ c × d → b ≡ d
  ×-injʳ refl = refl

_≟ᴼ_ : DecidableEquality Obj
𝟙       ≟ᴼ 𝟙       = yes refl
(‵ s)   ≟ᴼ (‵ t)   = map′ (cong ‵_) ‵-inj (s ≟ᵀ t)
(a × b) ≟ᴼ (c × d) = both (a ≟ᴼ c) (b ≟ᴼ d)
  where
  both : _ → _ → _
  both (yes refl) (yes refl) = yes refl
  both (no ¬p)    _          = no (¬p ∘ ×-injˡ)
  both (yes _)    (no ¬q)    = no (¬q ∘ ×-injʳ)
𝟙       ≟ᴼ (‵ _)   = no λ ()
𝟙       ≟ᴼ (_ × _) = no λ ()
(‵ _)   ≟ᴼ 𝟙       = no λ ()
(‵ _)   ≟ᴼ (_ × _) = no λ ()
(_ × _) ≟ᴼ 𝟙       = no λ ()
(_ × _) ≟ᴼ (‵ _)   = no λ ()

------------------------------------------------------------------------
-- UIP, and stripping a known index from a packed equality.

uip-ℕ : UIP ℕ
uip-ℕ = Decidable⇒UIP.≡-irrelevant ℕ._≟_

uip-P : UIP Prod
uip-P = Decidable⇒UIP.≡-irrelevant _≟ᴾ_

uip-T : UIP Ty
uip-T = Decidable⇒UIP.≡-irrelevant _≟ᵀ_

uip-O : UIP Obj
uip-O = Decidable⇒UIP.≡-irrelevant _≟ᴼ_

strip : ∀ {a b} {I : Set a} {F : I → Set b} → UIP I →
        ∀ {i} {x y : F i} → (Σ I F ∋ (i , x)) ≡ (i , y) → x ≡ y
strip u = ,-injectiveʳ-UIP u

------------------------------------------------------------------------
-- Packed equality for families indexed by two objects (generators,
-- morphisms), and sound-only decision procedures for them.

open import Data.Maybe.Base using (Maybe; just; nothing)

Het₂ : (F : Obj → Obj → Set) {A B A′ B′ : Obj} → F A B → F A′ B′ → Set
Het₂ F {A} {B} {A′} {B′} x y =
  _≡_ {A = Σ Obj λ A → Σ Obj λ B → F A B} (A , B , x) (A′ , B′ , y)

-- A positive answer.  Consumers match `dom` and `cod` but use `eq` only
-- in proofs.  Matching `eq` (or building it by matching a sub-proof) in
-- code that runs would make the type-checker evaluate it, which for a
-- literal n costs memory linear in n (PLAN.md §4, "Emitting at
-- type-checking time").
record Same (F : Obj → Obj → Set) {A B A′ B′ : Obj} (x : F A B) (y : F A′ B′) : Set where
  constructor agreed
  field
    dom : A ≡ A′
    cod : B ≡ B′
    eq  : Het₂ F x y

unpack : ∀ {F : Obj → Obj → Set} {A B} {x y : F A B} → Het₂ F x y → x ≡ y
unpack e = strip uip-O (strip uip-O e)

-- The answer for a generator determined by types already compared.
yes! : ∀ {F : Obj → Obj → Set} {A B} {x : F A B} → Maybe (Same F x x)
yes! = just (agreed refl refl refl)

Dec₂ : (F : Obj → Obj → Set) → Set
Dec₂ F = ∀ {A B A′ B′} (x : F A B) (y : F A′ B′) → Maybe (Same F x y)

-- A decision as a Maybe.
⌊_⌋ : ∀ {a} {A : Set a} {x y : A} → Relation.Nullary.Decidable.Core.Dec (x ≡ y) → Maybe (x ≡ y)
⌊ yes p ⌋ = just p
⌊ no _  ⌋ = nothing
