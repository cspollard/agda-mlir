{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M5 test: row-wise argmax (NN.Argmax) on a 5×4 matrix read at run time
-- (test/am_data.py: rows with ties, negatives, all equal), written to
-- pred.csv; make test-io checks it against the reference world, and the
-- data script's comment gives NumPy's answer (first maximum wins).
------------------------------------------------------------------------

module Testing.Argmax where

open import Data.Fin.Base using (zero)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.String.Base using (String)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)

open import Syntax.Ty
open import Linear.Index using (ι; _⊗_)
open import Signature.Arith using (const; S)
open import Signature.Real using (printBody)
open import Signature.Cmp using (printCmp)
open import Signature.Linalg using (Tsr; printLinalg)
open import Signature.Iota using (printIota)
open import Codegen.Emit using (_⊕ᴱ_)
open import NN.Argmax using (LI; argmax)
open import Testing.Oracle using (Σ; ⟦_⟧ᴳ; eqΣ)

open import Syntax.Free Σ hiding (Δ)
open import Syntax.Prog Σ
open import Syntax.Free.Subst LI Σ using (rename)

inputs : List String
inputs = "build/am/z.csv" ∷ []

program : Prog 0 𝟙 (S i32)
program =
  withFile "build/am/z.csv" read (readTᴾ zero (ι 5 ⊗ ι 4) f32) (ret π₂) >>=ᴾ
  withFile "build/am/pred.csv" write
    (printTᴾ (file zero) (ι 5) f32 (rename inj₂ (argmax f32 tt 5 4) ∘ π₂)) (ret !) ⨾
  ret (gen (inj₁ (inj₁ (inj₁ (const i32 0)))) ∘ !)

open import Codegen.Prog ((printBody ⊕ᴱ printCmp) ⊕ᴱ (printLinalg ⊕ᴱ printIota)) eqΣ using () renaming (program to emitProgram)

mlir : String
mlir = emitProgram program

open import Semantics.Float using (oracle; showᶠ; parseᶠ)
open import Semantics.Prog Σ oracle using (module Semantics)
open import Semantics.IO using (world)
open import Testing.IO using (outcome)
open Semantics ⟦_⟧ᴳ (λ x → x) showᶠ parseᶠ 10000 using (execIn)

expectedIn : List (String ∧ String) → String
expectedIn files = outcome (execIn (world "" "" files []) program)
