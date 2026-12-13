{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Pseudo-random numbers as ordinary programs: counter-based, pure.
--
-- A key is a rank-0 i32 tensor.  The random bits of a tensor on Z are
--
--   bits k z = hash (k , flat z)      flat z the row-major index of z,
--
-- one `map` over Z (flat z from iota, Signature.Iota), so a random
-- tensor is a morphism Key ⇒ Tsr Z s like any other: no state, no
-- effects, and the same key gives the same tensor.  The hash is
--
--   hash (k , c) = L (k xor L (c + 0x9e3779b9))
--   L x          = lowbias32: x ^= x >> 16; x *= 0x7feb352d;
--                             x ^= x >> 15; x *= 0x846ca68b; x ^= x >> 16
--
-- (Wellons' lowbias32 integer finaliser, a bijection of 32-bit words
-- with near-ideal avalanche; for a fixed key c ↦ hash (k , c) is a
-- bijection too, so a stream never repeats within 2^32 counters).  The
-- constant keeps hash (0 , 0) ≠ 0 (L 0 = 0).
--
-- Keys are split as split k = (hash (k , 0) , hash (k , 1)) (foldIn n
-- k = hash (k , n)).  As in JAX, a key that has been split should not
-- be used to sample: its children are its first random words.
--
-- Samplers (exact functions of the bits, no rounding, except normal):
--   uniform32  f32 in [0, 1):  (bits >> 8) · 2^-24
--   uniform64  f64 in [0, 1):  ((a >> 5) · 2^26 + (b >> 6)) · 2^-53 with
--              a, b the bits at counters 2·flat z and 2·flat z + 1
--              (NumPy's random_double)
--   uniformInt n  i32 in [0, n):  bits remui n (bias ≤ n / 2^32)
--   bernoulli  f32 in {0, 1}:  [u < p], u = uniform32, p a rank-0 input
--   normal, normal′  N(0, 1) at f32 or f64 by Box–Muller (below)
--   he Z s n   normal · √(2 / n): He initialisation for fan-in n
--
-- RNG has no laws: nothing here is proven beyond typing; the tests
-- (Testing.RNG, test/rng.sh) check the emitted code bit for bit against
-- the oracle and a NumPy replay, plus statistical smoke tests.
------------------------------------------------------------------------

module NN.Random where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.ListAction using (product)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Syntax.Sig using (Sig; _⊕_)
open import Linear.Index using (Prod; 𝟏; ι; _⊗_; dimsᴾ; unit; π₁ⁱ; π₂ⁱ)
open import Linear.Index.Affine using (idᵃ; fromⁱ)
open import Signature.Arith using (S; add; mul; const)
open import Signature.Real using (Body)
import Signature.Real as Re
open import Signature.Linalg using (Linalg; Tsr; map; []; _∷_)
open import Signature.Iota using (Iota; iota; uitofpᵀ)
import Syntax.Free Body as B

LI : Sig
LI = Linalg ⊕ Iota

import Syntax.Free LI as F
open F using (_⇒_)

Key : Obj
Key = Tsr 𝟏 i32

------------------------------------------------------------------------
-- Scalar bodies

private
  L : ∀ {A B} → Linalg A B → A ⇒ B
  L g = F.gen (inj₁ g)

  I : ∀ {A B} → Iota A B → A ⇒ B
  I g = F.gen (inj₂ g)

  -- The inputs of a one-input map.
  one : ∀ {A} → A ⇒ A × 𝟙
  one = F.⟨ F.id , F.! ⟩

  module _ {s : Scalar} where
    lit : ∀ {A} → ℕ → A B.⇒ S s
    lit n = B.gen (inj₁ (const s n)) B.∘ B.!

    add′ mul′ : ∀ {A} → A B.⇒ S s → A B.⇒ S s → A B.⇒ S s
    add′ f g = B.gen (inj₁ (add s)) B.∘ B.⟨ f , g ⟩
    mul′ f g = B.gen (inj₁ (mul s)) B.∘ B.⟨ f , g ⟩

  -- Arguments of a body.
  a₀ : ∀ {s X} → S s × X B.⇒ S s
  a₀ = B.π₁
  a₁ : ∀ {s X} → S s × (S s × X) B.⇒ S s
  a₁ = B.π₁ B.∘ B.π₂

  xor shr rem : ∀ {A} → A B.⇒ S i32 → A B.⇒ S i32 → A B.⇒ S i32
  xor f g = B.gen (inj₂ (Re.xori i32)) B.∘ B.⟨ f , g ⟩
  shr f g = B.gen (inj₂ (Re.shrui i32)) B.∘ B.⟨ f , g ⟩
  rem f g = B.gen (inj₂ (Re.remui i32)) B.∘ B.⟨ f , g ⟩

  -- x ^= x >> k
  xorshift : ℕ → S i32 B.⇒ S i32
  xorshift k = xor B.id (shr B.id (lit k))

  timesC : ℕ → S i32 B.⇒ S i32
  timesC c = mul′ B.id (lit c)

-- Wellons' lowbias32.
lowbias32 : S i32 B.⇒ S i32
lowbias32 = xorshift 16 B.∘ timesC 2221713035 B.∘ xorshift 15 B.∘ timesC 2146121005 B.∘ xorshift 16

-- hash (k , c) = L (k xor L (c + 0x9e3779b9)).
hash : ∀ {A} → A B.⇒ S i32 → A B.⇒ S i32 → A B.⇒ S i32
hash k c = lowbias32 B.∘ xor k (lowbias32 B.∘ add′ c (lit 2654435769))

------------------------------------------------------------------------
-- Counters and bits

size : Prod → ℕ
size Z = product (dimsᴾ Z)

-- The row-major index of every position: z ↦ flat z.
counter : ∀ Z → 𝟙 ⇒ Tsr Z i32
counter 𝟏       = L (map i32 [] (lit 0))
counter (ι n)   = I (iota i32 n)
counter (S ⊗ T) =
  L (map i32 (fromⁱ π₁ⁱ ∷ fromⁱ π₂ⁱ ∷ []) (add′ (mul′ a₀ (lit (size T))) a₁))
  F.∘ F.⟨ counter S , F.⟨ counter T , F.! ⟩ ⟩

-- hash (k , f (flat z)) at every z, for a body f on the counter.
bitsAt : ∀ Z → S i32 B.⇒ S i32 → Key ⇒ Tsr Z i32
bitsAt Z f =
  L (map i32 (fromⁱ unit ∷ idᵃ Z ∷ []) (hash a₀ (f B.∘ a₁)))
  F.∘ F.⟨ F.id , F.⟨ counter Z F.∘ F.! , F.! ⟩ ⟩

bits : ∀ Z → Key ⇒ Tsr Z i32
bits Z = bitsAt Z B.id

------------------------------------------------------------------------
-- Keys

foldIn : ℕ → Key ⇒ Key
foldIn n = L (map i32 (fromⁱ unit ∷ []) (hash a₀ (lit n))) F.∘ one

split : Key ⇒ Key × Key
split = F.⟨ foldIn 0 , foldIn 1 ⟩

-- A key from a literal.
key : ∀ {A} → ℕ → A ⇒ Key
key n = L (map i32 [] (lit n)) F.∘ F.!

------------------------------------------------------------------------
-- Samplers

private
  -- x ↦ uitofp (x >> k) at f32 or f64.
  topBits : ∀ Z t .{fl : True (Signature.Arith.isFloat t)} → ℕ → Tsr Z i32 ⇒ Tsr Z t
  topBits Z t {fl} k =
    I (uitofpᵀ i32 t Z {fl}) F.∘ L (map i32 (idᵃ Z ∷ []) (shr a₀ (lit k))) F.∘ one

  divC : ∀ s .{fl : True (Signature.Arith.isFloat s)} {A} → A B.⇒ S s → ℕ → A B.⇒ S s
  divC s {fl} f n = B.gen (inj₂ (Re.div s {fl})) B.∘ B.⟨ f , lit n ⟩

-- f32 in [0, 1), multiples of 2^-24, from the bits at counters f (flat z).
uniform32At : ∀ Z → S i32 B.⇒ S i32 → Key ⇒ Tsr Z f32
uniform32At Z f =
  L (map f32 (idᵃ Z ∷ []) (divC f32 a₀ 16777216)) F.∘ one F.∘ topBits Z f32 8 F.∘ bitsAt Z f

-- f64 in [0, 1), multiples of 2^-53, from the bits at counters
-- 2 · f (flat z) and 2 · f (flat z) + 1.
uniform64At : ∀ Z → S i32 B.⇒ S i32 → Key ⇒ Tsr Z f64
uniform64At Z f =
  L (map f64 (idᵃ Z ∷ idᵃ Z ∷ []) (divC f64 (add′ (mul′ a₀ (lit 67108864)) a₁) 9007199254740992))
  F.∘ F.⟨ topBits Z f64 5 F.∘ bitsAt Z (mul′ f (lit 2))
        , F.⟨ topBits Z f64 6 F.∘ bitsAt Z (add′ (mul′ f (lit 2)) (lit 1)) , F.! ⟩ ⟩

uniform32 : ∀ Z → Key ⇒ Tsr Z f32
uniform32 Z = uniform32At Z B.id

uniform64 : ∀ Z → Key ⇒ Tsr Z f64
uniform64 Z = uniform64At Z B.id

-- i32 in [0, n) (n > 0).
uniformInt : ∀ Z → ℕ → Key ⇒ Tsr Z i32
uniformInt Z n = L (map i32 (idᵃ Z ∷ []) (rem a₀ (lit n))) F.∘ one F.∘ bits Z

-- 1 with probability p, else 0: [u < p] = 1 − [u ≥ p].
bernoulli : ∀ Z → Key × Tsr 𝟏 f32 ⇒ Tsr Z f32
bernoulli Z =
  L (map f32 (idᵃ Z ∷ fromⁱ unit ∷ [])
         (B.gen (inj₂ (Re.sub f32)) B.∘ B.⟨ lit 1 , B.gen (inj₂ (Re.ge f32)) B.∘ B.⟨ a₀ , a₁ ⟩ ⟩))
  F.∘ F.⟨ uniform32 Z F.∘ F.π₁ , F.⟨ F.π₂ , F.! ⟩ ⟩

------------------------------------------------------------------------
-- Normal samples (Box–Muller)
--
--   z  = √(−2 · ln (1 − u₁)) · cos (2π · u₂)      (normal)
--   z′ = √(−2 · ln (1 − u₁)) · sin (2π · u₂)      (normal′, independent of z)
--
-- with u₁, u₂ the uniforms of the float type at counters 2 · flat z and
-- 2 · flat z + 1 (f32: uniform32At; f64: uniform64At, so counters 4c to
-- 4c + 3).  1 − u₁ is in (0, 1] and exact, so ln never sees 0; −2 · t
-- is computed exactly as 0 − (t + t).  2π is the float nearest to it,
-- a dyadic quotient of two exact literals: 13176795 / 2^21 at f32,
-- 7074237752028440 / 2^50 at f64.  At f32 |z| ≤ √(48 ln 2) ≈ 5.77
-- (u₁ has 24 bits), at f64 ≤ 8.57.  Not exact: ln, √, cos and sin are
-- rounded (PLAN.md §1.8), so the tests compare with a tolerance.

private
  module _ (s : Scalar) .(fl : True (Signature.Arith.isFloat s)) where
    sub′ div′ : ∀ {A} → A B.⇒ S s → A B.⇒ S s → A B.⇒ S s
    sub′ f g = B.gen (inj₂ (Re.sub s {fl})) B.∘ B.⟨ f , g ⟩
    div′ f g = B.gen (inj₂ (Re.div s {fl})) B.∘ B.⟨ f , g ⟩

    un : ∀ {A} → (∀ s .{fl : True (Signature.Arith.isFloat s)} → Re.Real (S s) (S s)) →
         A B.⇒ S s → A B.⇒ S s
    un g f = B.gen (inj₂ (g s {fl})) B.∘ f

    -- The float nearest to 2π, as numerator / 2^k.
    twoPi : ∀ {A} → A B.⇒ S s
    twoPi = div′ (lit (num s)) (lit (den s))
      where num den : Scalar → ℕ
            num f32 = 13176795
            num _   = 7074237752028440
            den f32 = 2097152
            den _   = 1125899906842624

    -- (u₁, u₂) ↦ √(0 − (t + t)) · trig (2π · u₂), t = ln (1 − u₁).
    boxMuller : (∀ s .{fl : True (Signature.Arith.isFloat s)} → Re.Real (S s) (S s)) →
                S s × (S s × 𝟙) B.⇒ S s
    boxMuller trig =
      mul′ (un Re.sqrt (sub′ (lit 0) (add′ t t))) (un trig (mul′ twoPi a₁))
      where t = un Re.log (sub′ (lit 1) a₀)

  -- u₁ and u₂ at s.
  uniforms : ∀ Z s → Key ⇒ Tsr Z s × (Tsr Z s × 𝟙)
  uniforms Z f32 = F.⟨ uniform32At Z (mul′ B.id (lit 2))
                     , F.⟨ uniform32At Z (add′ (mul′ B.id (lit 2)) (lit 1)) , F.! ⟩ ⟩
  uniforms Z f64 = F.⟨ uniform64At Z (mul′ B.id (lit 2))
                     , F.⟨ uniform64At Z (add′ (mul′ B.id (lit 2)) (lit 1)) , F.! ⟩ ⟩
  uniforms Z s   = F.⟨ L (map s [] (lit 0)) F.∘ F.! , F.⟨ L (map s [] (lit 0)) F.∘ F.! , F.! ⟩ ⟩

  normalWith : ∀ Z s .{fl : True (Signature.Arith.isFloat s)} →
               (∀ s .{fl : True (Signature.Arith.isFloat s)} → Re.Real (S s) (S s)) → Key ⇒ Tsr Z s
  normalWith Z s {fl} trig = L (map s (idᵃ Z ∷ idᵃ Z ∷ []) (boxMuller s fl trig)) F.∘ uniforms Z s

-- Standard normal samples at a float type.
normal normal′ : ∀ Z s .{fl : True (Signature.Arith.isFloat s)} → Key ⇒ Tsr Z s
normal  Z s {fl} = normalWith Z s {fl} Re.cos
normal′ Z s {fl} = normalWith Z s {fl} Re.sin

-- He initialisation: normal · √(2 / fanIn).
he : ∀ Z s .{fl : True (Signature.Arith.isFloat s)} → ℕ → Key ⇒ Tsr Z s
he Z s {fl} fanIn =
  L (map s (idᵃ Z ∷ []) (mul′ a₀ (B.gen (inj₂ (Re.sqrt s {fl})) B.∘ B.gen (inj₂ (Re.div s {fl})) B.∘ B.⟨ lit 2 , lit fanIn ⟩)))
  F.∘ one F.∘ normal Z s {fl}
