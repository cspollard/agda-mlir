{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Training the CNN of NN.CNN with minibatch SGD (M6): an instance of
-- the training loop NN.Loop, as Testing.Train is for the MLP.
--
-- The network is NN.CNN's net (conv ⊳ relu ⊳ pool ▹ dense), its inputs
-- read as (nb·b) × H × W × c and scaled by 1/255 in the program; the
-- convolution's and the max-pool's window reads are differentiated by
-- scatter (Signature.Linalg.scatterᵃ).  Parameters: init_k.csv,
-- init_kb.csv, init_w.csv, init_wb.csv (kernel, its bias, dense
-- weights and bias; He initialisation with fan-ins kh·kw·c and
-- ph·pw·f); trained: cnn_k.csv, cnn_kb.csv, cnn_w.csv, cnn_wb.csv,
-- which the inference program (Testing.CNN) reads.
--
-- `small` (f64, initial parameters read) is checked against the
-- reference handler by make test-io; `mnist` (f32, He initialisation
-- from seed 0) trains on MNIST (make mnist-train-cnn).
------------------------------------------------------------------------

module Testing.TrainCNN where

open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using (List; [])
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.String.Base using (String)
open import Data.Unit.Base using (tt)

open import Syntax.Ty using (Scalar; f32; f64; i32)
open import Linear.Index using (Prod; ι; _⊗_)
open import Signature.Arith using (S; isFloat)
open import NN.CNN using (net; module Sizes)
open import Signature.Linalg.Conv using (Ext)
open import NN.Loss using (crossEntropy)
open import NN.Train using (SGD)
import NN.Loop as Loop
open import Signature.Full using (Σ; eqΣ; printΣ)
open import Testing.Oracle using (⟦_⟧ᴳ)
open import Syntax.Prog Σ using (Prog)

record Config : Set where
  field
    s            : Scalar
    fl           : True (isFloat s)
    b c f kh kw ph pw m : ℕ   -- batch, channels, filters, kernel (suc kh × suc kw),
                              -- pooled extents (suc ph × suc pw), classes
    nb epochs    : ℕ      -- batches per epoch, epochs
    k d          : ℕ      -- learning rate k/d
    dir          : String
    seed         : Maybe ℕ  -- He initialisation from this key, or read init_*.csv
    shuffle      : ℕ        -- the seed of the per-epoch shuffles

module _ (cfg : Config) where
  open Config cfg
  open Sizes s fl b c f kh kw ph pw m using (oh; ow)

  -- One image.
  Img : Prod
  Img = ι (Ext 1 oh kh) ⊗ ι (Ext 1 ow kw) ⊗ ι c

  task : Loop.Task s fl b Img (ι m)
  task = record
    { net = net s fl {b} {c} {f} {kh} {kw} {ph} {pw} {m}
    ; prep = Loop.divideBy s fl _ 255 ; loss = crossEntropy s fl b m
    ; optimiser = SGD _ k d
    ; files = ("k" , "kb") , ("w" , "wb") ; initial = "init_" ; trained = "cnn_"
    ; dir = dir ; nb = nb ; epochs = epochs ; seed = seed ; shuffle = shuffle }

  -- The files the program reads.
  inputs : List String
  inputs = Loop.inputs s fl b Img (ι m) task

  -- The program, if the loss has a gradient.
  program : Maybe (Prog 0 _ (S i32))
  program = Loop.program s fl b Img (ι m) task

open import Codegen.Prog printΣ eqΣ using () renaming (program to emitProgram)

mlir : Config → String
mlir cfg = maybe′ emitProgram "// no gradient\n" (program cfg)

open import Semantics.Float using (oracle; showᶠ; parseᶠ)
open import Semantics.Prog Σ oracle using (module Semantics)
open import Semantics.IO using (world)
open import Testing.IO using (outcome)

open Semantics ⟦_⟧ᴳ (λ x → x) showᶠ parseᶠ 10000 using (execIn)

expectedIn : Config → List (String ∧ String) → String
expectedIn cfg files =
  maybe′ (λ p → outcome (execIn (world "" "" files []) p)) "no gradient\n" (program cfg)

-- Batch 2 of 5×5 single-channel images, a 2×2 kernel with 2 filters
-- (conv 4×4), pooled to 2×2, dense to 3 classes; 2 batches, 2 epochs.
small : Config
small = record { s = f64 ; fl = tt ; b = 2 ; c = 1 ; f = 2 ; kh = 1 ; kw = 1 ; ph = 1 ; pw = 1 ; m = 3
               ; nb = 2 ; epochs = 2 ; k = 1 ; d = 4 ; dir = "build/train-cnn" ; seed = nothing ; shuffle = 5 }

-- MNIST: 28×28 images, 3×3 kernel with 8 filters (conv 26×26), pooled
-- to 13×13, dense to 10 classes; batch 100, 600 batches per epoch.
mnist : Config
mnist = record { s = f32 ; fl = tt ; b = 100 ; c = 1 ; f = 8 ; kh = 2 ; kw = 2 ; ph = 12 ; pw = 12 ; m = 10
               ; nb = 600 ; epochs = 5 ; k = 1 ; d = 5 ; dir = "build/mnist/trained_cnn" ; seed = just 0 ; shuffle = 0 }
