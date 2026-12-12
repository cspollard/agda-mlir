{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M5 test: tensor I/O.  The program writes a matrix as CSV with scalar
-- prints, reads it back as a tensor, reads a vector (mixed separators,
-- a negative entry), an i32 matrix and a rank-0 i64 tensor, and prints
-- tensors (including transpose and matvec results) to stdout and to a
-- file.  As for Testing.IO, test/io.sh compares the executable's world
-- with the reference handler's.
------------------------------------------------------------------------

module Testing.TensorIO where

open import Data.Fin.Base using (zero)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Syntax.Sig using (Sig; _⊕_)
open import Linear.Index using (ι; _⊗_; 𝟏)
open import Signature.Arith using (add; mul; const; S)
open import Signature.Real using (Body; div; printBody)
import Signature.Real
open import Signature.Cmp as Cmp using (Cmp; lt; cast; printCmp)
open import Signature.Linalg using (Linalg; Tsr; printLinalg)
import Signature.Linalg
import Signature.Linalg.Named as N
open import Codegen.Emit using (_⊕ᴱ_)

Σ : Sig
Σ = (Body ⊕ Cmp) ⊕ Linalg

open import Syntax.Free Σ hiding (Δ)
open import Syntax.Prog Σ

private
  variable
    Γ : Obj

  _+′_ _*′_ : ∀ {s} → Γ ⇒ S s → Γ ⇒ S s → Γ ⇒ S s
  f +′ g = gen (inj₁ (inj₁ (inj₁ (add _)))) ∘ ⟨ f , g ⟩
  f *′ g = gen (inj₁ (inj₁ (inj₁ (mul _)))) ∘ ⟨ f , g ⟩

  _/′_ : Γ ⇒ S f32 → Γ ⇒ S f32 → Γ ⇒ S f32
  f /′ g = gen (inj₁ (inj₁ (inj₂ (div f32)))) ∘ ⟨ f , g ⟩

  _<′_ : ∀ {s} → Γ ⇒ S s → Γ ⇒ S s → Γ ⇒ S i1
  f <′ g = gen (inj₁ (inj₂ (lt _))) ∘ ⟨ f , g ⟩

  lit : ∀ s → ℕ → Γ ⇒ S s
  lit s n = gen (inj₁ (inj₁ (inj₁ (const s n)))) ∘ !

  toF32 : Γ ⇒ Index → Γ ⇒ S f32
  toF32 f = gen (inj₁ (inj₂ (cast i64 f32))) ∘ gen (inj₁ (inj₂ (cast index i64))) ∘ f

  linalg : ∀ {A B} → Linalg A B → Γ ⇒ A → Γ ⇒ B
  linalg g f = gen (inj₂ g) ∘ f

  iv : ∀ {A} → (Γ × Index) × A ⇒ Index
  iv = π₂ ∘ π₁

  M V K : _
  M = ι 3 ⊗ ι 4
  V = ι 4
  K = ι 2 ⊗ ι 2

  mPath vPath kPath zPath tPath : String
  mPath = "build/tio/m.csv"
  vPath = "build/tio/v.csv"
  kPath = "build/tio/k.csv"
  zPath = "build/tio/z.csv"
  tPath = "build/tio/mt.csv"

  -- m.csv: the 3×4 matrix (4i + j) / 4, by scalar prints.
  writeM : Prog 0 Γ 𝟙
  writeM = withFile mPath write (for 3 ! (for 4 ! cell (ret !)) (ret !)) (ret !)
    where
      cell : ∀ {Δ} → Prog 1 ((((Δ × Index) × 𝟙) × Index) × 𝟙) 𝟙
      cell =
        printᴾ (file zero) f32
          (((toF32 (iv ∘ π₁ ∘ π₁) *′ lit f32 4) +′ toF32 iv) /′ lit f32 4) ⨾
        if (iv <′ lit index 3) (putsᴾ (file zero) ",") (putsᴾ (file zero) "\n") (ret !)

  -- Other inputs, as literal text.
  writeRaw : String → String → Prog 0 Γ 𝟙
  writeRaw p s = withFile p write (putsᴾ (file zero) s) (ret !)

  readFrom : String → ∀ T s → Prog 0 Γ (‵ tensor T s)
  readFrom p T s = withFile p read (readTᴾ zero T s) (ret π₂)

main : Prog 0 𝟙 (S i32)
main =
  writeM ⨾
  writeRaw vPath "1 2\n  3,-4\n" ⨾
  writeRaw kPath "7, -8\n9,10\n" ⨾
  writeRaw zPath "42\n" ⨾
  readFrom mPath M f32 >>=ᴾ
  readFrom vPath V f32 >>=ᴾ
  readFrom kPath K i32 >>=ᴾ
  readFrom zPath 𝟏 i64 >>=ᴾ
  -- context: ((((𝟙 × m) × v) × k) × z)
  putsᴾ stdout "m:\n" ⨾ printTᴾ stdout M f32 m ⨾
  putsᴾ stdout "v:\n" ⨾ printTᴾ stdout V f32 v ⨾
  putsᴾ stdout "k:\n" ⨾ printTᴾ stdout K i32 (π₂ ∘ π₁) ⨾
  putsᴾ stdout "z:\n" ⨾ printTᴾ stdout 𝟏 i64 π₂ ⨾
  putsᴾ stdout "m v:\n" ⨾ printTᴾ stdout (ι 3) f32 (linalg (N.matvec f32 3 4) ⟨ m , ⟨ v , ! ⟩ ⟩) ⨾
  withFile tPath write (printTᴾ (file zero) (ι 4 ⊗ ι 3) f32 (linalg (N.transpose f32 3 4) ⟨ m , ! ⟩)) (ret !) ⨾
  ret (lit i32 0)
  where
    m : (((Γ × ‵ tensor M f32) × ‵ tensor V f32) × ‵ tensor K i32) × ‵ tensor 𝟏 i64 ⇒ ‵ tensor M f32
    m = π₂ ∘ π₁ ∘ π₁ ∘ π₁
    v : (((Γ × ‵ tensor M f32) × ‵ tensor V f32) × ‵ tensor K i32) × ‵ tensor 𝟏 i64 ⇒ ‵ tensor V f32
    v = π₂ ∘ π₁ ∘ π₁

------------------------------------------------------------------------

open import Signature.DecEq using (eq⊕; eqBody; eqCmp)
open import Signature.Linalg.DecEq using (eqLinalg)
open import Codegen.Prog ((printBody ⊕ᴱ printCmp) ⊕ᴱ printLinalg) (eq⊕ (eq⊕ eqBody eqCmp) eqLinalg) using (program)

mlir : String
mlir = program main

open import Semantics.Float using (oracle; oracleOps; oracleCmp; showᶠ; parseᶠ)
open import Semantics.Reference oracle using (RefCC; ⟦_⟧ᵀ)
open import Semantics.Prog Σ oracle using (module Semantics)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (Gens)
open import Testing.IO using (outcome)
module BodyR = Signature.Real.Reference oracle oracleOps
module CmpR  = Cmp.Reference oracle oracleCmp
module LinR  = Signature.Linalg.Reference oracle oracleOps

⟦_⟧ᴳ : Gens
⟦ inj₁ (inj₁ b) ⟧ᴳ = BodyR.⟦ b ⟧ᴳ
⟦ inj₁ (inj₂ c) ⟧ᴳ = CmpR.⟦ c ⟧ᴳ
⟦ inj₂ l        ⟧ᴳ = LinR.⟦ l ⟧ᴳ

open Semantics ⟦_⟧ᴳ (λ b → b) showᶠ parseᶠ 10000 using (exec)

expected : String
expected = outcome (exec main)
