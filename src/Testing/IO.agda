{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M4 test: an effectful program that loops, logs to stderr, writes
-- CSV files and sets its exit code.  `mlir` is the emitted program;
-- `expected` is the world the reference semantics (at the Float
-- oracle) predicts, run by the reference handler.  test/io.sh runs
-- the executable and compares its stdout, stderr, files and exit
-- code with `expected` (integers exactly, floats to a tolerance).
--
-- Expected-world format: sections "== stdout", "== stderr",
-- "== file PATH" (each followed by the contents), "== exit N".
------------------------------------------------------------------------

module Testing.IO where

open import Data.Fin.Base using (zero; suc)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String; _++_; concat)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Syntax.Sig using (Sig; _⊕_)
open import Signature.Arith using (Arith; add; mul; const; S)
open import Signature.Real using (Real; Body; div; printBody; RealOps)
import Signature.Real
open import Signature.Cmp as Cmp using (Cmp; lt; cast; printCmp)
open import Codegen.Emit using (_⊕ᴱ_)

Σ : Sig
Σ = Body ⊕ Cmp

open import Syntax.Free Σ hiding (Δ)
open import Syntax.Prog Σ

------------------------------------------------------------------------
-- Pure shorthands

private
  variable
    Γ : Obj

  _+′_ _*′_ : ∀ {s} → Γ ⇒ S s → Γ ⇒ S s → Γ ⇒ S s
  f +′ g = gen (inj₁ (inj₁ (add _))) ∘ ⟨ f , g ⟩
  f *′ g = gen (inj₁ (inj₁ (mul _))) ∘ ⟨ f , g ⟩

  _/′_ : Γ ⇒ S f32 → Γ ⇒ S f32 → Γ ⇒ S f32
  f /′ g = gen (inj₁ (inj₂ (div f32))) ∘ ⟨ f , g ⟩

  _<′_ : ∀ {s} → Γ ⇒ S s → Γ ⇒ S s → Γ ⇒ S i1
  f <′ g = gen (inj₂ (lt _)) ∘ ⟨ f , g ⟩

  lit : ∀ s → ℕ → Γ ⇒ S s
  lit s n = gen (inj₁ (inj₁ (const s n))) ∘ !

  toI64 : Γ ⇒ Index → Γ ⇒ S i64
  toI64 f = gen (inj₂ (cast index i64)) ∘ f

  toI32 : Γ ⇒ Index → Γ ⇒ S i32
  toI32 f = gen (inj₂ (cast index i32)) ∘ f

  toF32 : Γ ⇒ S i64 → Γ ⇒ S f32
  toF32 f = gen (inj₂ (cast i64 f32)) ∘ f

  -- In a loop body ((Γ × Index) × state): the index and the state.
  iv : ∀ {A} → (Γ × Index) × A ⇒ Index
  iv = π₂ ∘ π₁

  st : ∀ {A} → (Γ × Index) × A ⇒ A
  st = π₂

------------------------------------------------------------------------
-- The program

private
  tablePath halfPath : String
  tablePath = "build/io/table.csv"
  halfPath  = "build/io/half.csv"

  -- table.csv (file 1): a 4×5 multiplication table, one row per i;
  -- half.csv (file 0, appended): i and i/2 as f32.
  tables : Prog 2 Γ 𝟙
  tables =
    putsᴾ (file (suc zero)) "a,b,c,d,e\n" ⨾
    putsᴾ (file zero) "i,half\n" ⨾
    for 4 ! row (ret !)
    where
      -- Inner body: i is the outer index, j the inner one.
      cell : ∀ {Δ} → Prog 2 ((((Δ × Index) × 𝟙) × Index) × 𝟙) 𝟙
      cell =
        printᴾ (file (suc zero)) i64
          (toI64 ((iv ∘ π₁ ∘ π₁) +′ lit index 1) *′ toI64 (iv +′ lit index 1)) ⨾
        if (iv <′ lit index 4) (putsᴾ (file (suc zero)) ",") (putsᴾ (file (suc zero)) "\n") (ret !)
      row : ∀ {Δ} → Prog 2 ((Δ × Index) × 𝟙) 𝟙
      row =
        for 5 ! cell (ret π₂) ⨾
        printᴾ (file zero) i64 (toI64 iv) ⨾
        putsᴾ (file zero) "," ⨾
        printᴾ (file zero) f32 (toF32 (toI64 iv) /′ lit f32 2) ⨾
        putsᴾ (file zero) "\n"

  -- Sum of squares of 0..9, logging each step to stderr.
  sumSquares : Prog 0 Γ (S i32)
  sumSquares = for 10 (lit i32 0) step (ret π₂)
    where
      step : ∀ {Δ} → Prog 0 ((Δ × Index) × S i32) (S i32)
      step =
        putsᴾ stderr "step " ⨾ printᴾ stderr index iv ⨾
        putsᴾ stderr ": acc=" ⨾ printᴾ stderr i32 st ⨾ putsᴾ stderr "\n" ⨾
        ret (st +′ (toI32 iv *′ toI32 iv))

  -- Fibonacci numbers, with a two-value loop state.
  fibs : Prog 0 Γ 𝟙
  fibs =
    putsᴾ stdout "fib:" ⨾
    for 12 ⟨ lit i64 0 , lit i64 1 ⟩ step (ret !) ⨾
    putsᴾ stdout "\n"
    where
      step : ∀ {Δ} → Prog 0 ((Δ × Index) × (S i64 × S i64)) (S i64 × S i64)
      step = putsᴾ stdout " " ⨾ printᴾ stdout i64 (π₁ ∘ st) ⨾
             ret ⟨ π₂ ∘ st , (π₁ ∘ st) +′ (π₂ ∘ st) ⟩

  -- Powers of 3 below 1000 (scf.while).
  powers : Prog 0 Γ 𝟙
  powers =
    putsᴾ stdout "pow3:" ⨾
    while (lit i32 1) (π₂ <′ lit i32 1000)
          (putsᴾ stdout " " ⨾ printᴾ stdout i32 π₂ ⨾ ret (π₂ *′ lit i32 3))
          (putsᴾ stdout " (stop " ⨾ printᴾ stdout i32 π₂ ⨾ putsᴾ stdout ")\n")

  -- Exit code: the sum of squares (285), seen by the shell mod 256.
  verdict : Prog 0 (Γ × S i32) (S i32)
  verdict =
    if (π₂ <′ lit i32 300) (putsᴾ stdout "small\n") (putsᴾ stdout "big\n") (ret (π₂ ∘ π₁))

main : Prog 0 𝟙 (S i32)
main =
  putsᴾ stdout "M4: effects and control flow\n" ⨾
  withFile tablePath write (withFile halfPath append tables (ret !)) (ret !) ⨾
  fibs ⨾
  powers ⨾
  (sumSquares >>=ᴾ verdict)

------------------------------------------------------------------------
-- Emitted MLIR

open import Signature.DecEq using (eq⊕; eqBody; eqCmp)
open import Codegen.Prog (printBody ⊕ᴱ printCmp) (eq⊕ eqBody eqCmp) using (program)

mlir : String
mlir = program main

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
expected = outcome (exec main)
