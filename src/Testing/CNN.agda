{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M5 test: CNN inference (NN.CNN) with weights loaded at run time, an
-- instance of NN.Classify.
--
-- Like Testing.MLP: the program reads x.csv and the parameters (conv
-- kernel and bias, dense weights and bias; prefixed `cnn_`) from `dir`,
-- and writes cnn_logits.csv, cnn_probs.csv and cnn_pred.csv.  `small`
-- is checked by make test-io against the reference world (seeded from
-- disk by the driver); `mnist` by make mnist against NumPy.
------------------------------------------------------------------------

module Testing.CNN where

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
open import NN.CNN using (net; module Sizes)
open import Signature.Linalg.Conv using (Ext)

record Net : Set where
  field
    b c f kh kw ph pw m : ℕ
    dir                 : String

module _ (cfg : Net) where
  open Net cfg
  open Sizes f32 tt b c f kh kw ph pw m using (oh; ow)

  -- One image.
  Img : Prod
  Img = ι (Ext 1 oh kh) ⊗ ι (Ext 1 ow kw) ⊗ ι c

  classifier : C.Classifier f32 tt b Img m
  classifier = record
    { net = net f32 tt {b} {c} {f} {kh} {kw} {ph} {pw} {m} ; files = ("k" , "kb") , ("w" , "wb")
    ; params = "cnn_" ; out = "cnn_" ; dir = dir }

  -- The files the program reads.
  inputs : List String
  inputs = C.inputs f32 tt b Img m classifier

  program : Prog 0 _ (S i32)
  program = C.program f32 tt b Img m classifier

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

-- The small network checked by make test-io: 2 images of 5×7×2, a 2×2
-- kernel with 3 filters (conv 4×6), pooled to 2×3, dense to 4.
small : Net
small = record { b = 2 ; c = 2 ; f = 3 ; kh = 1 ; kw = 1 ; ph = 1 ; pw = 2 ; m = 4 ; dir = "build/cnn" }

-- MNIST: 28×28×1 images, 3×3 kernel with 8 filters (conv 26×26), pooled
-- to 13×13, dense to 10.
mnist : Net
mnist = record { b = 10000 ; c = 1 ; f = 8 ; kh = 2 ; kw = 2 ; ph = 12 ; pw = 12 ; m = 10 ; dir = "build/mnist" }

-- The same network with parameters trained by Testing.TrainCNN.mnist
-- (the test images are linked there as x.csv).
mnistTrained : Net
mnistTrained = record mnist { dir = "build/mnist/trained_cnn" }
