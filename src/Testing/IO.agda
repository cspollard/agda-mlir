{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M4 test: an effectful program that loops, logs to stderr, writes
-- CSV files and sets its exit code, written in the named front end
-- (Syntax.Prog.Term; this test exercises named files, for, while, if).  `mlir` is the emitted program;
-- `expected` is the world the reference semantics (at the Float
-- oracle) predicts, run by the reference handler.  test/io.sh runs
-- the executable and compares its stdout, stderr, files and exit
-- code with `expected` (integers exactly, floats to a tolerance).
--
-- Expected-world format: sections "== stdout", "== stderr",
-- "== file PATH" (each followed by the contents), "== exit N".
------------------------------------------------------------------------

module Testing.IO where

open import Data.List.Base as List using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String; _++_; concat)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty hiding (fst; snd)
open import Syntax.Sig using (Sig; _⊕_)
open import Signature.Arith using (Arith; add; mul; const; S)
open import Signature.Real using (Real; Body; div; printBody; RealOps)
import Signature.Real
open import Signature.Cmp as Cmp using (Cmp; lt; cast; printCmp)
open import Codegen.Emit using (_⊕ᴱ_)

Σ : Sig
Σ = Body ⊕ Cmp

open import Syntax.Prog Σ using (Prog)
open import Syntax.Term Σ using (Cx; Tm; ε; ⟨⟩; _,_; fst; snd; op)
open import Syntax.Prog.Term Σ

------------------------------------------------------------------------
-- Pure shorthands

private
  variable
    Γ : Cx

infixl 6 _+′_
infixl 7 _*′_ _/′_
infix  4 _<′_

private
  _+′_ _*′_ : ∀ {s} → Tm Γ (S s) → Tm Γ (S s) → Tm Γ (S s)
  a +′ b = op (inj₁ (inj₁ (add _))) (a , b)
  a *′ b = op (inj₁ (inj₁ (mul _))) (a , b)

  _/′_ : Tm Γ (S f32) → Tm Γ (S f32) → Tm Γ (S f32)
  a /′ b = op (inj₁ (inj₂ (div f32))) (a , b)

  _<′_ : ∀ {s} → Tm Γ (S s) → Tm Γ (S s) → Tm Γ (S i1)
  a <′ b = op (inj₂ (lt _)) (a , b)

  lit : ∀ s → ℕ → Tm Γ (S s)
  lit s n = op (inj₁ (inj₁ (const s n))) ⟨⟩

  toI64 : Tm Γ Index → Tm Γ (S i64)
  toI64 a = op (inj₂ (cast index i64)) a

  toI32 : Tm Γ Index → Tm Γ (S i32)
  toI32 a = op (inj₂ (cast index i32)) a

  toF32 : Tm Γ (S i64) → Tm Γ (S f32)
  toF32 a = op (inj₂ (cast i64 f32)) a

  -- puts as a whole (branch) program.
  puts′ : ∀ {H} → Out H → String → Pg H Γ 𝟙
  puts′ o s = do
    puts o s
    skip

------------------------------------------------------------------------
-- The program, in the named front end (Syntax.Prog.Term)

private
  tablePath halfPath : String
  tablePath = "build/io/table.csv"
  halfPath  = "build/io/half.csv"

main : Pg 0 ε (S i32)
main = do
  puts stdout "M4: effects and control flow\n"
  -- table.csv: a 4×5 multiplication table, one row per i;
  -- half.csv (appended): i and i/2 as f32.
  withFile tablePath write λ table → do
    withFile halfPath append λ half → do
      puts (file table) "a,b,c,d,e\n"
      puts (file half) "i,half\n"
      for 4 ⟨⟩ λ i _ → do
        for 5 ⟨⟩ λ j _ → do
          print (file table) (toI64 (i +′ lit index 1) *′ toI64 (j +′ lit index 1))
          if j <′ lit index 4 then puts′ (file table) "," else puts′ (file table) "\n"
          skip
        print (file half) (toI64 i)
        puts (file half) ","
        print (file half) (toF32 (toI64 i) /′ lit f32 2)
        puts (file half) "\n"
        skip
      skip
    skip
  -- Fibonacci numbers, with a two-value loop state.
  puts stdout "fib:"
  for 12 (lit i64 0 , lit i64 1) λ _ ab → do
    puts stdout " "
    print stdout (fst ab)
    return (snd ab , fst ab +′ snd ab)
  puts stdout "\n"
  -- Powers of 3 below 1000 (scf.while).
  puts stdout "pow3:"
  x ← while (lit i32 1) (λ x → x <′ lit i32 1000) λ x → do
    puts stdout " "
    print stdout x
    return (x *′ lit i32 3)
  puts stdout " (stop "
  print stdout x
  puts stdout ")\n"
  -- Casts from and to i1: true is 1 (not -1) as an index, and a float
  -- casts to i1 as its truncation modulo 2.
  puts stdout "casts:"
  print stdout (toI64 (op (inj₂ (cast i1 index)) (lit i32 1 <′ lit i32 2)))
  for 4 ⟨⟩ λ i _ → do
    puts stdout " "
    print stdout (op (inj₂ (cast i1 i32)) (op (inj₂ (cast f32 i1)) (toF32 (toI64 i))))
    skip
  puts stdout "\n"
  -- Sum of squares of 0..9, logging each step to stderr.
  acc ← for 10 (lit i32 0) λ i acc → do
    puts stderr "step "
    print stderr i
    puts stderr ": acc="
    print stderr acc
    puts stderr "\n"
    return (acc +′ toI32 i *′ toI32 i)
  -- Exit code: the sum of squares (285), seen by the shell mod 256.
  if acc <′ lit i32 300 then puts′ stdout "small\n" else puts′ stdout "big\n"
  return acc

------------------------------------------------------------------------
-- Emitted MLIR

open import Signature.DecEq using (eq⊕; eqBody; eqCmp)
open import Codegen.Prog (printBody ⊕ᴱ printCmp) (eq⊕ eqBody eqCmp) using (program)

mlir : String
mlir = program (compileᴾ main)

------------------------------------------------------------------------
-- The reference world

open import Semantics.Float using (oracle; oracleOps; oracleCmp; showᶠ; parseᶠ)
open import Semantics.Reference oracle using (Car; RefCC; ⟦_⟧ᵀ)
open import Semantics.Prog Σ oracle using (module Semantics)
open import Semantics.IO using (Result; done; stuck; World; world)
module BodyR = Signature.Real.Reference oracle oracleOps
module CmpR  = Cmp.Reference oracle oracleCmp
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (Gens)

⟦_⟧ᴳ : Gens
⟦ inj₁ b ⟧ᴳ = BodyR.⟦ b ⟧ᴳ
⟦ inj₂ c ⟧ᴳ = CmpR.⟦ c ⟧ᴳ

open Semantics ⟦_⟧ᴳ (λ b → b) showᶠ parseᶠ 10000 using (exec)

-- The expected-world format (also used by Testing.TensorIO).
render : World → String → String
render (world o e fs _) code =
  concat ( "== stdout\n" ∷ o ∷ "== stderr\n" ∷ e
         ∷ List.map (λ (p , c) → "== file " ++ p ++ "\n" ++ c) fs
         List.++ "== exit " ∷ code ∷ "\n" ∷ [])

outcome : Result (Car i32) → String
outcome (done w c) = render w (showᶠ i32 c)
outcome (stuck w)  = render w "stuck"

expected : String
expected = outcome (exec (compileᴾ main))
