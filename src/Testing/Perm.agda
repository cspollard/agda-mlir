{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Tests of shuffling: the Feistel permutations of NN.Random and the
-- data-dependent gather and scalarᵀ of Signature.Iota.
--
-- perm: the emitted program and the reference handler (Testing.Oracle)
-- must agree bit for bit (test/rng.sh, test/rng_compare.py), and
-- test/perm_check.py checks every permutation file (every index exactly
-- once, and equal to a NumPy replay of the Feistel network):
--   * permutation tables σ_k on Z_a × Z_b for a × b = 3×5, 7×11, 1×13,
--     13×1, 2×2, 16×16 and 17×19 with 8 rounds, for the keys 42, 0
--     and 2^32 − 1; 7×11 with 3 rounds (odd: the halves end swapped)
--     and 3×5 with 0 rounds (the identity);
--   * rows 0, 123, 239 of 240×250 and 0, 299, 599 of 600×100 for the
--     three keys (the whole 60000-element tables are checked without
--     the oracle, `big`, test/perm_stats.py);
--   * the rows of 7×11 (permutationRow), one per iteration of a loop
--     whose index becomes the row as data (cast, scalarᵀ), which must
--     equal the table; foldInᵀ against foldIn;
--   * gather: rows of a 5×3 f32 matrix by i32 indices with out-of-range
--     values (5, 7, 100, −1, −2^31: all clamp to row 4); an i32 vector
--     (Z = 𝟏) by a 2×3 i64 index tensor (2^63 − 1 and −1 clamp); a
--     rank-0 index (Y = 𝟏) into f64 data; a loop gathering row i at
--     iteration i (row 5 clamps); and a 15×2 matrix permuted by the
--     3×5 table (Y of rank 2), as training does.
-- Each result goes to build/perm/<name>-<type>.csv.
-- perm-big (`big`): the 60000-element tables, emitted only, to
-- build/perm-big/ (test/perm_check.py, test/perm_stats.py).
------------------------------------------------------------------------

module Testing.Perm where

open import Data.Fin.Base using (zero)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Show using (show)
open import Data.String.Base using (String; _++_)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Linear.Index using (ι; _⊗_; 𝟏)
open import Signature.Arith using (S; const; isWord)
open import Data.Bool.Base using () renaming (T to True)
open import Signature.Real using (printBody)
open import Signature.Cmp using (printCmp; cast)
open import Signature.Linalg using (Tsr; printLinalg)
open import Signature.Iota using (gather; scalarᵀ; printIota)
open import Codegen.Emit using (_⊕ᴱ_)
open import NN.Random as R using (LI; Key)
open import Testing.Oracle using (Σ; ⟦_⟧ᴳ; eqΣ)

open import Syntax.Free Σ hiding (Δ)
open import Syntax.Prog Σ
open import Syntax.Free.Subst LI Σ using (rename)
import Syntax.Free LI as LF

private
  variable
    Γ : Obj

  lit : ∀ s → ℕ → Γ ⇒ S s
  lit s n = gen (inj₁ (inj₁ (inj₁ (const s n)))) ∘ !

  r : ∀ {A B} → A LF.⇒ B → A ⇒ B
  r = rename inj₂

  key : ℕ → Γ ⇒ Key
  key k = r (R.key k)

  -- An i32 scalar as a rank-0 tensor.
  asT : Γ ⇒ S i32 → Γ ⇒ Key
  asT f = gen (inj₂ (inj₂ (scalarᵀ i32))) ∘ f

  -- The loop index as an i32.
  ix : ∀ {Γ X} → (Γ × Index) × X ⇒ S i32
  ix = gen (inj₁ (inj₂ (cast index i32))) ∘ π₂ ∘ π₁

  dir bigDir : String
  dir    = "build/perm/"
  bigDir = "build/perm-big/"

  writeRaw : String → String → Prog 0 Γ 𝟙
  writeRaw p s = withFile (dir ++ p) write (putsᴾ (file zero) s) (ret !)

  readFrom : String → ∀ T s → Prog 0 Γ (‵ tensor T s)
  readFrom p T s = withFile (dir ++ p) read (readTᴾ zero T s) (ret π₂)

  outIn : String → String → ∀ T s → Γ ⇒ ‵ tensor T s → Prog 0 Γ 𝟙
  outIn d name T s f = withFile (d ++ name ++ ".csv") write (printTᴾ (file zero) T s f) (ret !)

  out : String → ∀ T s → Γ ⇒ ‵ tensor T s → Prog 0 Γ 𝟙
  out = outIn dir


------------------------------------------------------------------------
-- Permutations

private
  name : String → ℕ → ℕ → ℕ → String
  name tag a b n = "perm-" ++ tag ++ "-" ++ show a ++ "x" ++ show b ++ "-r" ++ show n ++ "-i32"

  tableIn : String → String → ℕ → ℕ → ℕ → ℕ → Prog 0 Γ 𝟙
  tableIn d tag k a b n = outIn d (name tag a b n) (ι a ⊗ ι b) i32 (r (R.permutation a b n) ∘ key k)

  table : String → ℕ → ℕ → ℕ → ℕ → Prog 0 Γ 𝟙
  table = tableIn dir


  tables : String → ℕ → Prog 0 Γ 𝟙
  tables tag k =
    table tag k 3 5 8 ⨾ table tag k 7 11 8 ⨾ table tag k 1 13 8 ⨾ table tag k 13 1 8 ⨾
    table tag k 2 2 8 ⨾ table tag k 16 16 8 ⨾ table tag k 17 19 8 ⨾
    table tag k 7 11 3 ⨾ table tag k 3 5 0 ⨾ skip

  -- The rows of 7×11, row j at iteration j, appended to one file.
  rows : Prog 0 Γ 𝟙
  rows =
    withFile (dir ++ "permrow-k42-7x11-r8-i32.csv") write
      (for 7 ! (printTᴾ (file zero) (ι 11) i32 (r (R.permutationRow 7 11 8) ∘ ⟨ key 42 , asT ix ⟩)) (ret !))
      (ret !)

  -- Rows of the 60000-element permutations (the whole tables are too
  -- big for the oracle, whose tensors are lists: see `big`).
  bigRow : String → ℕ → ℕ → ℕ → ℕ → Prog 0 Γ 𝟙
  bigRow tag k a b j =
    out ("permrow-" ++ tag ++ "-" ++ show a ++ "x" ++ show b ++ "-j" ++ show j ++ "-r8-i32") (ι b) i32
        (r (R.permutationRow a b 8) ∘ ⟨ key k , asT (lit i32 j) ⟩)

  bigRows : String → ℕ → Prog 0 Γ 𝟙
  bigRows tag k =
    bigRow tag k 240 250 0 ⨾ bigRow tag k 240 250 123 ⨾ bigRow tag k 240 250 239 ⨾
    bigRow tag k 600 100 0 ⨾ bigRow tag k 600 100 299 ⨾ bigRow tag k 600 100 599 ⨾ skip

  folds : Prog 0 Γ 𝟙
  folds =
    out "foldin-k42-n5-i32" 𝟏 i32 (r (R.foldIn 5) ∘ key 42) ⨾
    out "foldinT-k42-n5-i32" 𝟏 i32 (r R.foldInᵀ ∘ ⟨ key 42 , asT (lit i32 5) ⟩) ⨾
    skip

------------------------------------------------------------------------
-- Gather

private
  gx gi32 gi64 gv g15 : String
  gx   = "0.5, -1.25, 3\n1e-05, 2.5, -0\n7, 8, 9.75\n-3.5, 0.125, 1e+10\n42, -42, 0.1\n"
  gi32 = "0 4 2 5 7 100 -1 -2147483648\n"
  gi64 = "1 0 3\n-1 9223372036854775807 2\n"
  gv   = "10 -20 30 2147483647\n"
  g15  = "0 1\n2 3\n4 5\n6 7\n8 9\n10 11\n12 13\n14 15\n16 17\n18 19\n20 21\n22 23\n24 25\n26 27\n28 29\n"

  G : ∀ s t n Y Z .{w : True (isWord t)} → Γ ⇒ Tsr (ι (suc n) ⊗ Z) s → Γ ⇒ Tsr Y t → Γ ⇒ Tsr (Y ⊗ Z) s
  G s t n Y Z {w} x i = gen (inj₂ (inj₂ (gather s t n Y Z {w}))) ∘ ⟨ x , i ⟩

  gathers : Prog 0 Γ 𝟙
  gathers =
    writeRaw "gx" gx ⨾ writeRaw "gi32" gi32 ⨾ writeRaw "gi64" gi64 ⨾ writeRaw "gv" gv ⨾ writeRaw "g15" g15 ⨾
    readFrom "gx" (ι 5 ⊗ ι 3) f32 >>=ᴾ
    readFrom "gx" (ι 5 ⊗ ι 3) f64 >>=ᴾ
    readFrom "gi32" (ι 8) i32 >>=ᴾ
    readFrom "gi64" (ι 2 ⊗ ι 3) i64 >>=ᴾ
    readFrom "gv" (ι 4 ⊗ 𝟏) i32 >>=ᴾ
    readFrom "g15" (ι 15 ⊗ ι 2) f32 >>=ᴾ
    out "gather-rows-f32" ((ι 8) ⊗ ι 3) f32 (G f32 i32 4 (ι 8) (ι 3) x32 i32s) ⨾
    out "gather-vec-i32" ((ι 2 ⊗ ι 3) ⊗ 𝟏) i32 (G i32 i64 3 (ι 2 ⊗ ι 3) 𝟏 v i64s) ⨾
    out "gather-rank0-f64" (𝟏 ⊗ ι 3) f64 (G f64 i32 4 𝟏 (ι 3) x64 (asT (lit i32 2))) ⨾
    withFile (dir ++ "gather-loop-f32.csv") write
      (for 6 ! (printTᴾ (file zero) (𝟏 ⊗ ι 3) f32 (G f32 i32 4 𝟏 (ι 3) (x32 ∘ π₁ ∘ π₁) (asT ix))) (ret !))
      (ret !) ⨾
    out "gather-perm-f32" ((ι 3 ⊗ ι 5) ⊗ ι 2) f32 (G f32 i32 14 (ι 3 ⊗ ι 5) (ι 2) x15 (r (R.permutation 3 5 8) ∘ key 42)) ⨾
    skip
    where
      x32 x64 i32s i64s v x15 : ∀ {Δ A B C D E F} → ((((((Δ × A) × B) × C) × D) × E) × F) ⇒ _
      x32  = π₂ ∘ π₁ ∘ π₁ ∘ π₁ ∘ π₁ ∘ π₁
      x64  = π₂ ∘ π₁ ∘ π₁ ∘ π₁ ∘ π₁
      i32s = π₂ ∘ π₁ ∘ π₁ ∘ π₁
      i64s = π₂ ∘ π₁ ∘ π₁
      v    = π₂ ∘ π₁
      x15  = π₂

------------------------------------------------------------------------
-- The programs

-- Small cases, compared with the oracle.
main : Prog 0 𝟙 (S i32)
main =
  tables "k42" 42 ⨾ tables "k0" 0 ⨾ tables "kmax" 4294967295 ⨾
  bigRows "k42" 42 ⨾ bigRows "k0" 0 ⨾ bigRows "kmax" 4294967295 ⨾
  rows ⨾ folds ⨾ gathers ⨾
  ret (lit i32 0)

-- 60000 = 240 × 250 = 600 × 100, for the three keys: emitted only
-- (the oracle needs minutes: its tensors are vectors with linear-time
-- lookup); checked by test/perm_check.py against the NumPy replay,
-- which agrees with the oracle on the small tables and on rows of
-- these (main), and by test/perm_stats.py.
big : Prog 0 𝟙 (S i32)
big =
  bigs "k42" 42 ⨾ bigs "k0" 0 ⨾ bigs "kmax" 4294967295 ⨾
  epoch "e0" 0 ⨾ epoch "e1" 1 ⨾
  ret (lit i32 0)
  where
    bigs : String → ℕ → Prog 0 𝟙 𝟙
    bigs tag k = tableIn bigDir tag k 240 250 8 ⨾ tableIn bigDir tag k 600 100 8 ⨾ skip
    -- The epoch keys of MNIST training (seed 0, Testing.Train): the
    -- shuffle key foldIn 2 (key 0), then foldIn e.
    epoch : String → ℕ → Prog 0 𝟙 𝟙
    epoch tag e = outIn bigDir (name tag 600 100 8) (ι 600 ⊗ ι 100) i32
                      (r (R.permutation 600 100 8 LF.∘ R.foldIn e LF.∘ R.foldIn 2) ∘ key 0)

open import Codegen.Prog ((printBody ⊕ᴱ printCmp) ⊕ᴱ (printLinalg ⊕ᴱ printIota)) eqΣ
  using () renaming (program to emitProgram)

mlir bigMlir : String
mlir    = emitProgram main
bigMlir = emitProgram big

open import Semantics.Float using (oracle; showᶠ; parseᶠ)
open import Semantics.Prog Σ oracle using (module Semantics)
open import Testing.IO using (outcome)
open Semantics ⟦_⟧ᴳ (λ x → x) showᶠ parseᶠ 10000 using (exec)

expected : String
expected = outcome (exec main)
