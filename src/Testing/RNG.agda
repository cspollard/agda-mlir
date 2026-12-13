{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Tests of the integer bit operations (Signature.Real: xori, shrui,
-- shli, remui, uitofp; Signature.Iota: uitofpᵀ) and of the samplers
-- (NN.Random).
--
-- rng: the emitted program and the reference handler (Testing.Oracle)
-- must agree bit for bit (test/rng.sh, test/rng_compare.py):
--   * bit operations on i32 and i64 edge values (0, ±1, the extreme
--     signed values, shifts by 0 and width − 1, remainders by
--     0xFFFF…, products and sums that wrap), read at run time from
--     files the program writes first (so MLIR cannot fold them),
--     inside linalg bodies; uitofp to f32 and f64 (rounding ties to
--     even above 2^24 and 2^53, values ≥ 2^31 unsigned); and the same
--     operations on scalars (Body generators outside generics);
--   * random bits on a 3×5 shape, split keys, uniform f32 (4×50),
--     uniform f64, uniform integers in [0, 10) and Bernoulli(0.3),
--     for the keys 42, 0 and 2^32 − 1;
--   * normal samples (Box–Muller, both partners) at f32 and f64, and
--     He-initialised weights (fan-in 784), for the same keys.
--   Each result goes to build/rng/<name>-<type>.csv; files are
--   compared exactly at their type, except normal* files (ln, √, cos
--   and sin are not correctly rounded, and the oracle computes f32 in
--   double): those within a tolerance.
-- rng-stats: 10^5 samples of each sampler (no oracle: test/rng_stats.py
--   replays the hash in NumPy, bit for bit (normals: within a
--   tolerance), and runs statistical smoke tests).
------------------------------------------------------------------------

module Testing.RNG where

open import Data.Fin.Base using (zero)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.String.Base using (String; _++_)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Linear.Index using (Prod; ι; _⊗_; 𝟏)
open import Linear.Index.Affine using (idᵃ)
open import Signature.Arith using (S; add; mul; const; isWord; isFloat)
open import Data.Bool.Base using (_∧_) renaming (T to True)
open import Signature.Real using (printBody)
import Signature.Real as Re
open import Signature.Cmp using (printCmp)
open import Signature.Linalg using (Linalg; Tsr; map; []; _∷_; printLinalg)
open import Signature.Iota using (uitofpᵀ; printIota)
open import Codegen.Emit using (_⊕ᴱ_)
open import NN.Random as R using (LI; Key)
open import Testing.Oracle using (Σ; ⟦_⟧ᴳ; eqΣ)

open import Syntax.Free Σ hiding (Δ)
open import Syntax.Prog Σ
open import Syntax.Free.Subst LI Σ using (rename)
import Syntax.Free Re.Body as B
import Syntax.Free LI as LF

private
  variable
    Γ : Obj

  -- Body and Linalg generators in Σ.
  bodyG : ∀ {A B} → Re.Body A B → A ⇒ B
  bodyG g = gen (inj₁ (inj₁ g))

  lin : ∀ {A B} → Linalg A B → A ⇒ B
  lin g = gen (inj₂ (inj₁ g))

  lit : ∀ s → ℕ → Γ ⇒ S s
  lit s n = bodyG (inj₁ (const s n)) ∘ !

  -- A two-input pointwise map on ι n.
  map₂ : ∀ s n → (S s × (S s × 𝟙) B.⇒ S s) → Γ ⇒ Tsr (ι n) s → Γ ⇒ Tsr (ι n) s → Γ ⇒ Tsr (ι n) s
  map₂ s n b x y = lin (map s (idᵃ (ι n) ∷ idᵃ (ι n) ∷ []) b) ∘ ⟨ x , ⟨ y , ! ⟩ ⟩

  op₂ : ∀ {s} → Re.Body (S s × S s) (S s) → S s × (S s × 𝟙) B.⇒ S s
  op₂ g = B.gen g B.∘ B.⟨ B.π₁ , B.π₁ B.∘ B.π₂ ⟩

  dir : String
  dir = "build/rng/"

  writeRaw : String → String → Prog 0 Γ 𝟙
  writeRaw p s = withFile p write (putsᴾ (file zero) s) (ret !)

  readFrom : String → ∀ T s → Prog 0 Γ (‵ tensor T s)
  readFrom p T s = withFile p read (readTᴾ zero T s) (ret π₂)

  -- Print a tensor to its own file, name-type.csv.
  outIn : String → String → ∀ T s → Γ ⇒ ‵ tensor T s → Prog 0 Γ 𝟙
  outIn dir name T s f = withFile (dir ++ name ++ ".csv") write (printTᴾ (file zero) T s f) (ret !)

  out : String → ∀ T s → Γ ⇒ ‵ tensor T s → Prog 0 Γ 𝟙
  out = outIn dir

  outS : String → ∀ s → Γ ⇒ S s → Prog 0 Γ 𝟙
  outS name s f = withFile (dir ++ name ++ ".csv") write (printᴾ (file zero) s f ⨾ putsᴾ (file zero) "\n") (ret !)

------------------------------------------------------------------------
-- Bit operations on edge values

N : ℕ
N = 10

private
  xs32 ks32 ds32 xs64 ks64 ds64 : String
  xs32 = "0 1 2147483647 -2147483648 -1 305419896 -1412567278 16777217 16777219 -2147483647\n"
  ks32 = "0 1 31 16 8 31 5 1 24 30\n"
  ds32 = "1 7 10 3 -1 65536 -2147483648 2 16777216 1000000007\n"
  xs64 = "0 1 9223372036854775807 -9223372036854775808 -1 81985529216486895 -6066930334832433271 9007199254740993 9007199254740995 4294967295\n"
  ks64 = "0 1 63 32 8 63 5 1 11 31\n"
  ds64 = "1 7 10 3 -1 4294967296 -9223372036854775808 2 9007199254740992 1000000007\n"

  -- x, k, d read from files; context Γ × x × k × d.
  bitOps : ∀ s .{w : True (isWord s)} .{w₃₂ : True (isWord s ∧ isFloat f32)}
           .{w₆₄ : True (isWord s ∧ isFloat f64)} → String → String → String → String → Prog 0 Γ 𝟙
  bitOps s {w} {w₃₂} {w₆₄} tag xs ks ds =
    writeRaw (dir ++ "x" ++ tag) xs ⨾ writeRaw (dir ++ "k" ++ tag) ks ⨾ writeRaw (dir ++ "d" ++ tag) ds ⨾
    readFrom (dir ++ "x" ++ tag) (ι N) s >>=ᴾ
    readFrom (dir ++ "k" ++ tag) (ι N) s >>=ᴾ
    readFrom (dir ++ "d" ++ tag) (ι N) s >>=ᴾ
    out ("xori-" ++ tag) (ι N) s (map₂ s N (op₂ (inj₂ (Re.xori s {w}))) x d) ⨾
    out ("shrui-" ++ tag) (ι N) s (map₂ s N (op₂ (inj₂ (Re.shrui s {w}))) x k) ⨾
    out ("shli-" ++ tag) (ι N) s (map₂ s N (op₂ (inj₂ (Re.shli s {w}))) x k) ⨾
    out ("remui-" ++ tag) (ι N) s (map₂ s N (op₂ (inj₂ (Re.remui s {w}))) x d) ⨾
    out ("muli-" ++ tag) (ι N) s (map₂ s N (op₂ (inj₁ (mul s))) x d) ⨾
    out ("addi-" ++ tag) (ι N) s (map₂ s N (op₂ (inj₁ (add s))) x d) ⨾
    out ("uitofp-" ++ tag ++ "-f32") (ι N) f32 (gen (inj₂ (inj₂ (uitofpᵀ s f32 (ι N) {w₃₂}))) ∘ x) ⨾
    out ("uitofp-" ++ tag ++ "-f64") (ι N) f64 (gen (inj₂ (inj₂ (uitofpᵀ s f64 (ι N) {w₆₄}))) ∘ x) ⨾
    skip
    where
      x k d : ∀ {Δ T} → ((Δ × T) × T) × T ⇒ T
      x = π₂ ∘ π₁ ∘ π₁
      k = π₂ ∘ π₁
      d = π₂

  -- Body generators outside generics (constants: MLIR may fold them).
  scalarOps : Prog 0 Γ 𝟙
  scalarOps =
    outS "sxori-i32" i32 (bodyG (inj₂ (Re.xori i32)) ∘ ⟨ lit i32 4294967295 , lit i32 252645135 ⟩) ⨾
    outS "sshrui-i32" i32 (bodyG (inj₂ (Re.shrui i32)) ∘ ⟨ lit i32 2147483653 , lit i32 31 ⟩) ⨾
    outS "sshli-i64" i64 (bodyG (inj₂ (Re.shli i64)) ∘ ⟨ lit i64 3 , lit i64 63 ⟩) ⨾
    outS "sremui-i32" i32 (bodyG (inj₂ (Re.remui i32)) ∘ ⟨ lit i32 4294967295 , lit i32 10 ⟩) ⨾
    outS "suitofp-f32" f32 (bodyG (inj₂ (Re.uitofp i32 f32)) ∘ lit i32 4294967295) ⨾
    outS "suitofp-f64" f64 (bodyG (inj₂ (Re.uitofp i64 f64)) ∘ lit i64 18446744073709551615) ⨾
    skip

------------------------------------------------------------------------
-- Samplers

private
  r : ∀ {A B} → A LF.⇒ B → A ⇒ B
  r = rename inj₂

  -- p = 3/10, a rank-0 f32 tensor.
  p3 : Γ ⇒ Tsr 𝟏 f32
  p3 = lin (map f32 [] (B.gen (inj₂ (Re.div f32)) B.∘ B.⟨ c 3 , c 10 ⟩)) ∘ !
    where c : ℕ → 𝟙 B.⇒ S f32
          c n = B.gen (inj₁ (const f32 n))

  samplers : String → ℕ → Prog 0 Γ 𝟙
  samplers tag k =
    out ("bits" ++ tag ++ "-i32") (ι 3 ⊗ ι 5) i32 (r (R.bits _) ∘ key) ⨾
    out ("split1" ++ tag ++ "-i32") 𝟏 i32 (π₁ ∘ r R.split ∘ key) ⨾
    out ("split2" ++ tag ++ "-i32") 𝟏 i32 (π₂ ∘ r R.split ∘ key) ⨾
    out ("split21" ++ tag ++ "-i32") 𝟏 i32 (π₁ ∘ r R.split ∘ π₂ ∘ r R.split ∘ key) ⨾
    out ("u32" ++ tag ++ "-f32") (ι 4 ⊗ ι 50) f32 (r (R.uniform32 _) ∘ key) ⨾
    out ("u64" ++ tag ++ "-f64") (ι 100) f64 (r (R.uniform64 _) ∘ key) ⨾
    out ("int" ++ tag ++ "-i32") (ι 100) i32 (r (R.uniformInt _ 10) ∘ key) ⨾
    out ("bern" ++ tag ++ "-f32") (ι 100) f32 (r (R.bernoulli _) ∘ ⟨ key , p3 ⟩) ⨾
    out ("normal" ++ tag ++ "-f32") (ι 4 ⊗ ι 25) f32 (r (R.normal _ f32) ∘ key) ⨾
    out ("normal2" ++ tag ++ "-f32") (ι 100) f32 (r (R.normal′ _ f32) ∘ key) ⨾
    out ("normal" ++ tag ++ "-f64") (ι 100) f64 (r (R.normal _ f64) ∘ key) ⨾
    out ("normal2" ++ tag ++ "-f64") (ι 100) f64 (r (R.normal′ _ f64) ∘ key) ⨾
    out ("normalhe" ++ tag ++ "-f32") (ι 10 ⊗ ι 10) f32 (r (R.he _ f32 784) ∘ key) ⨾
    skip
    where
      key : Γ ⇒ Key
      key = r (R.key k)

------------------------------------------------------------------------
-- The programs

main : Prog 0 𝟙 (S i32)
main =
  bitOps i32 "i32" xs32 ks32 ds32 ⨾
  bitOps i64 "i64" xs64 ks64 ds64 ⨾
  scalarOps ⨾
  samplers "-k42" 42 ⨾
  samplers "-k0" 0 ⨾
  samplers "-kmax" 4294967295 ⨾
  ret (lit i32 0)

-- 10^5 samples of each sampler, key 2024 (and its split children).
Big : Prod
Big = ι 100000

stats : Prog 0 𝟙 (S i32)
stats =
  out′ "bits-i32" Big i32 (r (R.bits Big) ∘ key) ⨾
  out′ "split1-i32" 𝟏 i32 (π₁ ∘ r R.split ∘ key) ⨾
  out′ "split2-i32" 𝟏 i32 (π₂ ∘ r R.split ∘ key) ⨾
  out′ "u32-f32" Big f32 (r (R.uniform32 Big) ∘ π₁ ∘ r R.split ∘ key) ⨾
  out′ "u64-f64" Big f64 (r (R.uniform64 Big) ∘ π₂ ∘ r R.split ∘ key) ⨾
  out′ "int-i32" Big i32 (r (R.uniformInt Big 10) ∘ key) ⨾
  out′ "bern-f32" Big f32 (r (R.bernoulli Big) ∘ ⟨ key , p3 ⟩) ⨾
  out′ "normal-f32" Big f32 (r (R.normal Big f32) ∘ key₂) ⨾
  out′ "normal2-f32" Big f32 (r (R.normal′ Big f32) ∘ key₂) ⨾
  out′ "normal-f64" Big f64 (r (R.normal Big f64) ∘ key₃) ⨾
  out′ "normal2-f64" Big f64 (r (R.normal′ Big f64) ∘ key₃) ⨾
  ret (lit i32 0)
  where
    key key₂ key₃ : 𝟙 ⇒ Key
    key  = r (R.key 2024)
    key₂ = r (R.key 2025)
    key₃ = r (R.key 2026)
    out′ : String → ∀ T s → 𝟙 ⇒ ‵ tensor T s → Prog 0 𝟙 𝟙
    out′ = outIn "build/rng-stats/"

open import Codegen.Prog ((printBody ⊕ᴱ printCmp) ⊕ᴱ (printLinalg ⊕ᴱ printIota)) eqΣ
  using () renaming (program to emitProgram)

mlir statsMlir : String
mlir      = emitProgram main
statsMlir = emitProgram stats

open import Semantics.Float using (oracle; showᶠ; parseᶠ)
open import Semantics.Prog Σ oracle using (module Semantics)
open import Testing.IO using (outcome)
open Semantics ⟦_⟧ᴳ (λ x → x) showᶠ parseᶠ 10000 using (exec)

expected : String
expected = outcome (exec main)
