{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M5 test: MLP inference with weights loaded at run time, an instance
-- of NN.Classify.
--
-- For a network of sizes batch b, input n, hidden h, output m (NN.MLP's
-- mlp), whose files are in `dir` (x.csv, w1.csv, b1.csv, w2.csv,
-- b2.csv, written before the program runs), the program reads them,
-- then writes the logits, their row-wise softmax and the predicted
-- classes to logits.csv, probs.csv and pred.csv.
--
-- `expectedIn files` is the reference world, starting from the given
-- input files: the driver reads them from disk (Driver.Main), so the
-- reference handler sees the same inputs as the executable.
------------------------------------------------------------------------

module Testing.MLP where

open import Data.List.Base using (List; [])
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.String.Base using (String)
open import Data.Unit.Base using (tt)

open import Syntax.Ty using (f32; i32)
open import Linear.Index using (Prod; ι; _⊗_)
open import Signature.Arith using (S)
open import Signature.Full using (Σ; printΣ; eqΣ)
open import Testing.Oracle using (⟦_⟧ᴳ)
open import Syntax.Prog Σ using (Prog)
import NN.Classify as C
open import NN.MLP using (mlp)

record Net : Set where
  field
    b n h m : ℕ
    dir     : String

module _ (net : Net) where
  open Net net

  classifier : C.Classifier f32 tt b (ι n) m
  classifier = record
    { net = mlp f32 tt b n h m ; files = ("w1" , "b1") , ("w2" , "b2")
    ; params = "" ; out = "" ; dir = dir }

  -- The files the program reads.
  inputs : List String
  inputs = C.inputs f32 tt b (ι n) m classifier

  program : Prog 0 _ (S i32)
  program = C.program f32 tt b (ι n) m classifier

------------------------------------------------------------------------

open import Codegen.Prog printΣ eqΣ using () renaming (program to emitProgram)

mlir : Net → String
mlir net = emitProgram (program net)

open import Semantics.Float using (oracle; showᶠ; parseᶠ)
open import Semantics.Prog Σ oracle using (module Semantics)
open import Semantics.IO using (world)
open import Testing.IO using (outcome)

open Semantics ⟦_⟧ᴳ (λ x → x) showᶠ parseᶠ 10000 using (execIn)

-- The reference world, from the given input files (path, contents).
expectedIn : Net → List (String ∧ String) → String
expectedIn net files = outcome (execIn (world "" "" files []) (program net))

-- The small network checked by make test-io.
small : Net
small = record { b = 3 ; n = 6 ; h = 5 ; m = 4 ; dir = "build/mlp" }

-- MNIST: the 10000 test images through a 784 → 128 → 10 MLP (make
-- mnist; checked against NumPy, since the oracle is too slow here).
mnist : Net
mnist = record { b = 10000 ; n = 784 ; h = 128 ; m = 10 ; dir = "build/mnist" }

-- The same network with parameters trained by Testing.Train.mnist.
mnistTrained : Net
mnistTrained = record mnist { dir = "build/mnist/trained" }
