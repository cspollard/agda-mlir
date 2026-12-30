{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The test oracle: Float as a *raw* semiring (operations only, no
-- laws) for the float types; for the integer types the rings ℤ/2^b
-- (reducing after every operation, exactly the machine's wrap-around
-- semantics, and keeping values bounded), with GF(2) = (Bool, xor, ∧)
-- for i1.  No proof may assume laws about the Float part.
------------------------------------------------------------------------

module Semantics.Float where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Float.Base as F using (Float)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Nat.Base as ℕ using (ℕ; _^_)
open import Linear.NatDiv using (_%′_)
open import Data.Bool.Properties using (xor-∧-commutativeRing)

open import Syntax.Ty using (Scalar; i1; i32; i64; index; f32; f64)

Float-rawSemiring : RawSemiring 0ℓ 0ℓ
Float-rawSemiring = record
  { Carrier = Float
  ; _≈_     = _≡_
  ; _+_     = F._+_
  ; _*_     = F._*_
  ; 0#      = 0.0
  ; 1#      = 1.0
  }

-- GF(2): i1 with xor and ∧ (matching arith.addi / arith.muli on i1).
GF2-rawSemiring : RawSemiring 0ℓ 0ℓ
GF2-rawSemiring =
  CommutativeSemiring.rawSemiring (CommutativeRing.commutativeSemiring xor-∧-commutativeRing)

-- ℤ/2^b, represented by ℕ in [0, 2^b).
Mod-rawSemiring : ℕ → RawSemiring 0ℓ 0ℓ
Mod-rawSemiring b = record
  { Carrier = ℕ
  ; _≈_     = _≡_
  ; _+_     = λ x y → red (x ℕ.+ y)
  ; _*_     = λ x y → red (x ℕ.* y)
  ; 0#      = 0
  ; 1#      = red 1
  }
  where
    red : ℕ → ℕ
    red x = x %′ (2 ^ b)

oracle : Scalar → RawSemiring 0ℓ 0ℓ
oracle i1    = GF2-rawSemiring
oracle i32   = Mod-rawSemiring 32
oracle i64   = Mod-rawSemiring 64
oracle index = Mod-rawSemiring 64
oracle f32   = Float-rawSemiring
oracle f64   = Float-rawSemiring

------------------------------------------------------------------------
-- The real-number operations at float types (IEEE, via Float).  At the
-- integer types no generator uses them; they are filled with
-- placeholders.

open import Data.Bool.Base using (if_then_else_)
open import Data.Integer.Base as ℤ₀ using (ℤ)
open import Data.Maybe.Base as Maybe₀ using (Maybe; just; nothing)
open import Signature.Real using (RealOps; BitOps)

private
  Car : Scalar → Set
  Car s = RawSemiring.Carrier (oracle s)

  lift₂ : (Float → Float → Float) → ∀ s → Car s → Car s → Car s
  lift₂ f f32 = f
  lift₂ f f64 = f
  lift₂ f _   = λ x _ → x

  -- IEEE ==: false on a NaN condition, which then counts as nonzero
  select₃ : ∀ s → Car s → Car s → Car s → Car s
  select₃ f32 c x y = if c F.≡ᵇ 0.0 then y else x
  select₃ f64 c x y = if c F.≡ᵇ 0.0 then y else x
  select₃ _   _ x _ = x

  lift₁ : (Float → Float) → ∀ s → Car s → Car s
  lift₁ f f32 = f
  lift₁ f f64 = f
  lift₁ f _   = λ x → x

  negInf : ∀ s → Car s
  negInf f32 = F.- (1.0 F.÷ 0.0)
  negInf f64 = F.- (1.0 F.÷ 0.0)
  negInf s   = RawSemiring.0# (oracle s)

  absF : Float → Float
  absF x = if x F.<ᵇ 0.0 then F.- x else x

  log1pF : Float → Float
  log1pF x = go (1.0 F.+ x)
    where
      go : Float → Float
      go u = if u F.≡ᵇ 1.0 then x else (F.log u F.* x) F.÷ (u F.- 1.0)

  expm1F : Float → Float
  expm1F x =
    if absF x F.<ᵇ 1.0e-5
    then x F.+ (0.5 F.* x F.* x) F.+ (x F.* x F.* x F.÷ 6.0)
    else F.e^ x F.- 1.0

  -- erf(x) to ~1e-16: non-alternating positive-term series for |x| <= 4.0,
  -- Lentz/backward continued fraction for 4.0 < |x| < 6.0, ±1 for |x| >= 6.0.
  erfPos : Float → Float
  erfPos x =
    if 6.0 F.≤ᵇ x then 1.0
    else if x F.≤ᵇ 4.0 then series 65 (2.0 F.* x F.* x) (F.fromℕ 1) 1.0 1.0
    else 1.0 F.- cf 20 (x F.* x) 0.0
    where
      twoOverSqrtPi : Float
      twoOverSqrtPi = 1.1283791670955126
      invSqrtPi : Float
      invSqrtPi = 0.5641895835477563
      series : ℕ → Float → Float → Float → Float → Float
      series 0          _   _ _    acc = twoOverSqrtPi F.* F.e^ (F.- (x F.* x)) F.* x F.* acc
      series (ℕ.suc k)  tx2 d term acc =
        let d′ = d F.+ 2.0
            t′ = term F.* (tx2 F.÷ d′)
        in series k tx2 d′ t′ (acc F.+ t′)
      cf : ℕ → Float → Float → Float
      cf 0         x2 q = invSqrtPi F.* F.e^ (F.- x2) F.÷ (x F.+ q)
      cf (ℕ.suc k) x2 q = cf k x2 ((0.5 F.* F.fromℕ (ℕ.suc k)) F.÷ (x F.+ q))

  erfF : Float → Float
  erfF x = if x F.<ᵇ 0.0 then F.- (erfPos (F.- x)) else erfPos x

  fromMaybeℤ : Float → Maybe ℤ → Float
  fromMaybeℤ _ (just z) = F.fromℤ z
  fromMaybeℤ x nothing  = x

  floorF : Float → Float
  floorF x = fromMaybeℤ x (F.⌊ x ⌋)

  ceilF : Float → Float
  ceilF x = fromMaybeℤ x (F.⌈ x ⌉)

------------------------------------------------------------------------
-- Bit operations on ℤ/2^b (b = 32, 64), exactly as the machine: xor
-- and shifts bit by bit, remainder and right shift unsigned, left shift
-- wrapping.  A shift by ≥ b (poison in MLIR) gives 0, a remainder by 0
-- (undefined) gives the dividend.  uitofp rounds to nearest, ties to
-- even, to the target's 24 or 53 significant bits, so it is exact (the
-- f32 result is an f32 value, although the oracle computes f32 in
-- double precision).

open import Data.Nat.Base using (zero; suc; _<ᵇ_; _≡ᵇ_)
open import Data.Bool.Base using (_∨_; _∧_)
open import Linear.NatDiv using (_/′_)
open import Data.Fin.Base using (Fin; fromℕ; inject≤)
open import Data.Nat.Base using (_⊓_; s≤s)
open import Data.Nat.Properties using (m⊓n≤n)

-- The low b bits of x xor y.
xorℕ : ℕ → ℕ → ℕ → ℕ
xorℕ zero    x y = 0
xorℕ (suc b) x y =
  (if (x %′ 2) ℕ.≡ᵇ (y %′ 2) then 0 else 1) ℕ.+ 2 ℕ.* xorℕ b (x /′ 2) (y /′ 2)

shrℕ shlℕ : ℕ → ℕ → ℕ → ℕ
shrℕ b x k = if k <ᵇ b then x /′ (2 ^ k) else 0
shlℕ b x k = if k <ᵇ b then (x ℕ.* 2 ^ k) %′ (2 ^ b) else 0

-- n rounded to p significant bits (ties to even).
roundSig : ℕ → ℕ → ℕ
roundSig p n = go (excess 64 n)
  where
    -- the number of low bits beyond p (fuel: 64-bit inputs)
    excess : ℕ → ℕ → ℕ
    excess zero    m = 0
    excess (suc f) m = if m <ᵇ 2 ^ p then 0 else suc (excess f (m /′ 2))
    -- q · 2^e′ rounded up when the dropped part r exceeds half (h),
    -- or equals it and q is odd.
    pick : ℕ → ℕ → ℕ → ℕ → ℕ
    pick q r h u = (if (h <ᵇ r) ∨ ((r ≡ᵇ h) ∧ (q %′ 2 ≡ᵇ 1)) then suc q else q) ℕ.* u
    go : ℕ → ℕ
    go zero    = n
    go (suc e) = pick (n /′ (2 ^ suc e)) (n %′ (2 ^ suc e)) (2 ^ e) (2 ^ suc e)

private
  bin : (ℕ → ℕ → ℕ → ℕ) → ∀ s → Car s → Car s → Car s
  bin f i32   = f 32
  bin f i64   = f 64
  bin f index = f 64
  bin f _     = λ x _ → x

  -- The unsigned value of an integer element.
  unsigned : ∀ s → Car s → ℕ
  unsigned i1    b = if b then 1 else 0
  unsigned i32   r = r
  unsigned i64   r = r
  unsigned index r = r
  unsigned f32   _ = 0
  unsigned f64   _ = 0

  toFloat : ∀ t → ℕ → Car t
  toFloat f32   n = F.fromℕ (roundSig 24 n)
  toFloat f64   n = F.fromℕ (roundSig 53 n)
  toFloat i1    n = n %′ 2 ℕ.≡ᵇ 1
  toFloat i32   n = n %′ (2 ^ 32)
  toFloat i64   n = n %′ (2 ^ 64)
  toFloat index n = n %′ (2 ^ 64)

-- An integer as a position of [0, n]: min (k, n) (clamping, as the
-- emitted gather does with arith.minui).
clampFin : ∀ n → ℕ → Fin (suc n)
clampFin n k = inject≤ (fromℕ (k ⊓ n)) (s≤s (m⊓n≤n k n))

oracleBits : BitOps oracle
oracleBits = record
  { xorᵇ    = bin xorℕ
  ; shrᵇ    = bin shrℕ
  ; shlᵇ    = bin shlℕ
  ; remᵇ    = bin (λ _ x y → x %′ y)
  ; uitofpᵇ = λ s t x → toFloat t (unsigned s x)
  ; clampᵇ  = λ s n x → clampFin n (unsigned s x)
  }

oracleOps : RealOps oracle
oracleOps = record
  { _−_ = lift₂ F._-_
  ; _÷_ = lift₂ F._÷_
  ; _⊔_ = lift₂ (λ x y → if x F.<ᵇ y then y else x)
  ; _≥ᶜ_ = lift₂ (λ x y → if x F.<ᵇ y then 0.0 else 1.0)
  ; selectᶜ = select₃
  ; e^  = lift₁ F.e^_
  ; ln  = lift₁ F.log
  ; -∞  = negInf
  ; √   = lift₁ F.sqrt
  ; sine = lift₁ F.sin
  ; cosine = lift₁ F.cos
  ; tanhᶜ = lift₁ F.tanh
  ; log1pᶜ = lift₁ log1pF
  ; expm1ᶜ = lift₁ expm1F
  ; absᶜ = lift₁ absF
  ; erfᶜ = lift₁ erfF
  ; floorᶜ = lift₁ floorF
  ; ceilᶜ = lift₁ ceilF
  ; powᶜ = lift₂ F._**_
  ; atan2ᶜ = lift₂ F.atan2
  ; bits = oracleBits
  }

------------------------------------------------------------------------
-- Comparisons, casts and printing, as the emitted code does them:
-- integers are two's complement (i1 widens unsigned, as arith.extui),
-- float→int truncates toward zero (fptosi), and f32 is computed at
-- double precision (so casts between floats are the identity here).

open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Show as ℤ
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.String.Base using (String)
open import Signature.Cmp using (CmpOps)

private
  signedℤ : ℕ → ℕ → ℤ
  signedℤ b r = if r ℕ.<ᵇ 2 ^ (b ℕ.∸ 1) then + r else ℤ.- (+ (2 ^ b ℕ.∸ r))

  -- z mod 2^b, as a carrier element.
  modℤ : ℤ → ℕ → ℕ
  modℤ (+ n)     m = n %′ m
  modℤ -[1+ n ]  m = (m ℕ.∸ (ℕ.suc n %′ m)) %′ m

  truncateℤ : Float → ℤ
  truncateℤ x = fromMaybe (if x F.<ᵇ 0.0 then F.⌈ x ⌉ else F.⌊ x ⌋)
    where
      fromMaybe : Maybe ℤ → ℤ
      fromMaybe (just z) = z
      fromMaybe nothing  = + 0

-- The integer an element stands for.
toℤᶠ : ∀ s → Car s → ℤ
toℤᶠ i1    b = if b then + 1 else + 0
toℤᶠ i32   r = signedℤ 32 r
toℤᶠ i64   r = signedℤ 64 r
toℤᶠ index r = signedℤ 64 r
toℤᶠ f32   x = truncateℤ x
toℤᶠ f64   x = truncateℤ x

fromℤᶠ : ∀ s → ℤ → Car s
fromℤᶠ i1    z = modℤ z 2 ℕ.≡ᵇ 1
fromℤᶠ i32   z = modℤ z (2 ^ 32)
fromℤᶠ i64   z = modℤ z (2 ^ 64)
fromℤᶠ index z = modℤ z (2 ^ 64)
fromℤᶠ f32   z = F.fromℤ z
fromℤᶠ f64   z = F.fromℤ z

private
  castᶠ : ∀ s t → Car s → Car t
  castᶠ f32 f32 x = x
  castᶠ f32 f64 x = x
  castᶠ f64 f32 x = x
  castᶠ f64 f64 x = x
  castᶠ s   t   x = fromℤᶠ t (toℤᶠ s x)

  ltᶠ : ∀ s → Car s → Car s → Bool
  ltᶠ i1  a b = a ∧ not b          -- signed: true is -1
  ltᶠ f32 x y = x F.<ᵇ y
  ltᶠ f64 x y = x F.<ᵇ y
  ltᶠ s   x y = not (toℤᶠ s y ℤ.≤ᵇ toℤᶠ s x)

oracleCmp : CmpOps oracle
oracleCmp = record { _<ᶜ_ = ltᶠ ; castᶜ = castᶠ ; isTrue = λ b → b }

-- Values as the runtime prints them (rt_fprint_*): integers in
-- decimal; floats as Agda shows them (compared up to precision).
showᶠ : ∀ s → Car s → String
showᶠ f32 x = F.show x
showᶠ f64 x = F.show x
showᶠ s   x = ℤ.show (toℤᶠ s x)

------------------------------------------------------------------------
-- Reading numbers back (Codegen.Prog: readT): [-]digits[.digits]
-- [e[+|-]digits], as printed by the runtime (%.9g) or by showᶠ.
-- Anything unreadable is 0.

open import Data.Char.Base as Char using (Char)
open import Data.List.Base as List using (List; []; _∷_)
import Data.String.Base as String
open import Agda.Builtin.Char using (primCharEquality)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧ᵖ_)
open import Function.Base using (case_of_)
open import Data.Bool.Base using (_∨_)

private
  digit : Char → Maybe ℕ
  digit c = if Char.isDigit c then just (Char.toℕ c ℕ.∸ 48) else nothing

  -- Leading digits: their value, their count, and the rest.
  digits : List Char → ℕ → ℕ → ℕ ∧ᵖ ℕ ∧ᵖ List Char
  digits []       v n = v , n , []
  digits (c ∷ cs) v n = more (digit c)
    where
      more : Maybe ℕ → ℕ ∧ᵖ ℕ ∧ᵖ List Char
      more (just d) = digits cs (v ℕ.* 10 ℕ.+ d) (ℕ.suc n)
      more nothing  = v , n , c ∷ cs

  sign : List Char → Bool ∧ᵖ List Char
  sign ('-' ∷ cs) = true , cs
  sign ('+' ∷ cs) = false , cs
  sign cs         = false , cs

  signed : Bool → ℕ → ℤ
  signed true  n = ℤ.- (+ n)
  signed false n = + n

  -- After the integer part: an optional fraction, then an exponent.
  fraction : List Char → ℕ ∧ᵖ ℕ ∧ᵖ List Char
  fraction ('.' ∷ cs) = digits cs 0 0
  fraction cs         = 0 , 0 , cs

  expo : List Char → ℤ
  expo (c ∷ cs) = if primCharEquality c 'e' ∨ primCharEquality c 'E'
                  then (case sign cs of λ (neg , ds) → case digits ds 0 0 of λ (v , _ , _) → signed neg v)
                  else + 0
  expo []       = + 0

  parseFloat : String → Float
  parseFloat s =
    case sign (String.toList s) of λ (neg , cs) →
    case digits cs 0 0 of λ (i , _ , rest) →
    case fraction rest of λ (f , nf , rest′) →
    case F.fromℕ (i ℕ.* 10 ^ nf ℕ.+ f) F.* (10.0 F.** F.fromℤ (expo rest′ ℤ.- + nf)) of λ x →
    if neg then F.- x else x

  parseInt : String → ℤ
  parseInt s =
    case sign (String.toList s) of λ (neg , cs) →
    case digits cs 0 0 of λ (v , _ , _) → signed neg v

parseᶠ : ∀ s → String → Car s
parseᶠ f32 x = parseFloat x
parseᶠ f64 x = parseFloat x
parseᶠ s   x = fromℤᶠ s (parseInt x)
