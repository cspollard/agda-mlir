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
-- Permutations (shuffling), below: σ_k, a pseudo-random bijection of
-- [0, a·b) by a Feistel network on Z_a × Z_b, as a table
-- (permutation) or one row of it at a time (permutationRow).
--
-- RNG has no laws: nothing here is proven beyond typing; the tests
-- (Testing.RNG, test/rng.sh) check the emitted code bit for bit against
-- the oracle and a NumPy replay, plus statistical smoke tests.
------------------------------------------------------------------------

module NN.Random where

open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using (List; replicate)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.ListAction using (product)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Syntax.Sig using (Sig; _⊕_)
open import Linear.Index using (Prod; 𝟏; ι; _⊗_; dimsᴾ; unit; π₁ⁱ; π₂ⁱ)
open import Linear.Index.Affine using (idᵃ; fromⁱ)
open import Signature.Arith using (S; add; mul; const)
open import Signature.Real using (Body)
import Signature.Real as Re
open import Signature.Linalg using (Linalg; Tsr; map; []; _∷_; Maps; Ins; Args)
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

------------------------------------------------------------------------
-- Pseudo-random permutations: a Feistel network on Z_a × Z_b
--
-- σ_k is a bijection of [0, a·b), written as pairs: p = i·b + j with
-- (i , j) ∈ Z_a × Z_b.  Round t (t < r) maps
--
--   (L , R) ↦ (R , (L + (hash (k_t , R) mod m)) mod m)
--
-- with m the modulus of L: a in even rounds, b in odd ones, so the
-- halves alternate between Z_a and Z_b (Z_a × Z_b → Z_b × Z_a →
-- Z_a × Z_b …), and k_t = foldIn t k.  Each round is a bijection for
-- any round function: given (R , L′), L = (L′ − F R) mod m.  The
-- arithmetic is exact in i32: L < m and F R mod m < m, so the sum is
-- below 2m ≤ 2^32 (a, b < 2^31).  After r rounds the pair is flattened
-- (L·b + R when r is even), so σ_k is a bijection for every key.
--
-- r = 8 rounds (four double rounds).  Two rounds already make every
-- output depend on every input; Luby–Rackoff/Patarin bounds for
-- pseudo-randomness need 3–4 rounds for large halves but more as the
-- halves get small (here a few hundred values each, and the whole
-- domain is used); 8 is what FF3-1 (format-preserving encryption over
-- small domains) uses, and costs 8 hashes per index (60000 indices: a
-- fraction of a millisecond).  Nothing statistical is proven: the
-- tests check the bijection on every index and run smoke statistics
-- (test/perm_stats.py).  The integer operations are lawless (BitOps),
-- so the bijection cannot be proved in the abstract semantics; it is
-- tested exhaustively.  For prime a·b there is no useful
-- factorisation (a = 1 makes σ_k a rotation); cycle walking would be
-- needed and is not done.

private
  keysFrom : ℕ → ∀ r → Key ⇒ Ins (replicate r 𝟏) i32
  keysFrom t zero    = F.!
  keysFrom t (suc r) = F.⟨ foldIn t , keysFrom (suc t) r ⟩

  unitMaps : ∀ {Z} r → Maps Z (replicate r 𝟏)
  unitMaps zero    = []
  unitMaps (suc r) = fromⁱ unit ∷ unitMaps r

  -- One round, modulus m, consuming its key: (L , R , k , ks) ↦ (R , L′ , ks).
  round : ∀ {K} → ℕ → S i32 × (S i32 × (S i32 × K)) B.⇒ S i32 × (S i32 × K)
  round m =
    B.⟨ a₁ , B.⟨ rem (add′ a₀ (rem (hash (B.π₁ B.∘ B.π₂ B.∘ B.π₂) a₁) (lit m))) (lit m)
               , B.π₂ B.∘ B.π₂ B.∘ B.π₂ ⟩ ⟩

  rounds : ℕ → ℕ → ∀ r → S i32 × (S i32 × Args (replicate r 𝟏) i32) B.⇒ S i32 × (S i32 × 𝟙)
  rounds m m′ zero    = B.id
  rounds m m′ (suc r) = rounds m′ m r B.∘ round m

  -- The modulus of R after r rounds: b after an even number.
  lastMod : ℕ → ℕ → ℕ → ℕ
  lastMod a b zero    = b
  lastMod a b (suc r) = lastMod b a r

-- The scalar body: (i , j , k₀ , … , k_{r−1}) ↦ σ (i·b + j).
feistel : ∀ a b r → Args (replicate (suc (suc r)) 𝟏) i32 B.⇒ S i32
feistel a b r = add′ (mul′ a₀ (lit (lastMod a b r))) a₁ B.∘ rounds a b r

-- The round keys k_t = foldIn t k, t < r.
roundKeys : ∀ r → Key ⇒ Ins (replicate r 𝟏) i32
roundKeys = keysFrom 0

-- σ_k as a table: (i , j) ↦ σ_k (i·b + j).  As a flat vector of length
-- a·b it lists the permuted order: position p holds σ_k p.
permutation : ∀ a b r → Key ⇒ Tsr (ι a ⊗ ι b) i32
permutation a b r =
  L (map i32 (fromⁱ π₁ⁱ ∷ fromⁱ π₂ⁱ ∷ unitMaps r) (feistel a b r))
  F.∘ F.⟨ I (iota i32 a) F.∘ F.! , F.⟨ I (iota i32 b) F.∘ F.! , roundKeys r ⟩ ⟩

-- Row j of the table (j < a, a rank-0 tensor): σ_k (j·b + i), i < b;
-- with a batches of b, the indices of batch j.
permutationRow : ∀ a b r → Key × Tsr 𝟏 i32 ⇒ Tsr (ι b) i32
permutationRow a b r =
  L (map i32 (fromⁱ unit ∷ idᵃ (ι b) ∷ unitMaps r) (feistel a b r))
  F.∘ F.⟨ F.π₂ , F.⟨ I (iota i32 b) F.∘ F.! , roundKeys r F.∘ F.π₁ ⟩ ⟩

-- foldIn with the counter as data: (k , n) ↦ hash (k , n).
foldInᵀ : Key × Tsr 𝟏 i32 ⇒ Key
foldInᵀ = L (map i32 (fromⁱ unit ∷ fromⁱ unit ∷ []) (hash a₀ a₁)) F.∘ F.⟨ F.π₁ , F.⟨ F.π₂ , F.! ⟩ ⟩

-- The number of rounds used for shuffling.
shuffleRounds : ℕ
shuffleRounds = 8
