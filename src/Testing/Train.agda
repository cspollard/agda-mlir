{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Training a two-layer MLP with minibatch SGD, Adam or AdamW (M6):
-- instances of the training loop NN.Loop.
--
-- The network is NN.MLP's mlp (dense ⊳ relu ▹ dense), its inputs
-- scaled by 1/255 in the program, the loss the batch's mean softmax
-- cross-entropy (NN.Loss).  Parameters: init_w1.csv, init_b1.csv,
-- init_w2.csv, init_b2.csv (read, or generated from the seed by the
-- layers' initialisers and written); trained: w1.csv, b1.csv, w2.csv,
-- b2.csv (with a prefix for the Adam runs), which the inference program
-- (Testing.MLP) reads.
--
-- `small`, `smallAdam` and `smallAdamW` (f64, initial parameters read)
-- are checked against the reference handler by make test-io, the last
-- two also against a NumPy replay; `mnist` (f32, He initialisation from
-- seed 0) trains on MNIST (make mnist-train), and `mnistAdamW` the same
-- with AdamW (make mnist-train-adam).
------------------------------------------------------------------------

module Testing.Train where

open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using (List; [])
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.String.Base using (String)
open import Data.Unit.Base using (tt)

open import Syntax.Ty using (Scalar; f32; f64; i32)
open import Linear.Index using (ι)
open import Signature.Arith using (S; isFloat)
open import NN.MLP using (mlp)
open import NN.Loss using (crossEntropy)
open import NN.Train using (Optimiser; SGD)
open import NN.Adam using (_//_; adamAt; adamWAt; adam)
import NN.Loop as Loop
open import Signature.Full using (Σ; eqΣ; printΣ)
open import Testing.Oracle using (⟦_⟧ᴳ)
open import Syntax.Prog Σ using (Prog)

record Config : Set where
  field
    s            : Scalar
    fl           : True (isFloat s)
    b n h m      : ℕ      -- batch, inputs, hidden, classes
    nb epochs    : ℕ      -- batches per epoch, epochs
    opt          : ∀ P → Optimiser P
    dir          : String
    out          : String   -- prefix of the trained files
    seed         : Maybe ℕ  -- He initialisation from this key, or read init_*.csv
    shuffle      : ℕ        -- the seed of the per-epoch shuffles

module _ (cfg : Config) where
  open Config cfg

  task : Loop.Task s fl b (ι n) (ι m)
  task = record
    { net = mlp s fl b n h m ; prep = Loop.divideBy s fl _ 255 ; loss = crossEntropy s fl b m
    ; optimiser = opt _
    ; files = ("w1" , "b1") , ("w2" , "b2") ; initial = "init_" ; trained = out
    ; dir = dir ; nb = nb ; epochs = epochs ; seed = seed ; shuffle = shuffle }

  -- The files the program reads.
  inputs : List String
  inputs = Loop.inputs s fl b (ι n) (ι m) task

  -- The program, if the loss has a gradient.
  program : Maybe (Prog 0 _ (S i32))
  program = Loop.program s fl b (ι n) (ι m) task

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

small : Config
small = record { s = f64 ; fl = tt ; b = 2 ; n = 6 ; h = 5 ; m = 3 ; nb = 3 ; epochs = 2
               ; opt = λ P → SGD P 1 2 ; dir = "build/train" ; out = "" ; seed = nothing ; shuffle = 5 }

smallAdam smallAdamW : Config
smallAdam  = record small { opt = adam (adamAt (1 // 10)) ; dir = "build/train-adam" }
smallAdamW = record small { opt = adam (adamWAt (1 // 10) (1 // 10)) ; dir = "build/train-adamw" }

mnist : Config
mnist = record { s = f32 ; fl = tt ; b = 100 ; n = 784 ; h = 128 ; m = 10 ; nb = 600 ; epochs = 5
               ; opt = λ P → SGD P 1 2 ; dir = "build/mnist/trained" ; out = "" ; seed = just 0 ; shuffle = 0 }

mnistAdamW : Config
mnistAdamW = record mnist { opt = adam (adamWAt (1 // 1000) (1 // 100)) ; out = "adamw_" }
