{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Training the CNN of NN.CNN with minibatch SGD (M6), as a Prog.
--
-- Like Testing.Train, for the convolutional network: reads initial
-- parameters (init_k.csv, init_kb.csv, init_w.csv, init_wb.csv:
-- kernel, its bias, dense weights and bias) or, given a seed, generates
-- them (He initialisation with fan-ins kh·kw·c and ph·pw·f, NN.Random.he,
-- kernel from the first key split from the seed, dense weights from the
-- second; zero biases) and writes them to those files; then for each
-- epoch opens
-- the training images (train_x.csv: rows of h·w·c pixel values, read
-- as b × H × W × c and scaled by 1/255 in the program) and one-hot
-- targets (train_y.csv), and for each of nb batches reads the next b
-- images and targets and takes one SGD step on the batch's mean
-- softmax cross-entropy, with the gradient from AD.Full (the
-- convolution's and the max-pool's window reads are differentiated by
-- scatter, Signature.Linalg.scatterᵃ).  It writes the trained
-- parameters as cnn_k.csv, cnn_kb.csv, cnn_w.csv, cnn_wb.csv, which
-- the inference program (Testing.CNN) reads.
--
-- `small` (f64, initial parameters read) is checked against the
-- reference handler by make test-io; `mnist` (f32, He initialisation
-- from seed 0) trains on MNIST (make mnist-train-cnn).
------------------------------------------------------------------------

module Testing.TrainCNN where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.String.Base using (String; _++_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)

open import Syntax.Ty
open import Linear.Index using (Prod; 𝟏; ι; _⊗_)
open import Linear.Index.Affine using (idᵃ)
open import Signature.Arith using (S; isFloat; const)
open import Signature.Real using (Body)
import Signature.Real as Re
open import Signature.Linalg using (Linalg; Tsr; map; []; _∷_)
import Syntax.Free Body as B
import Syntax.Free Linalg as FL
open import NN.CNN using (cnn; module Sizes)
open import NN.Loss using (crossEntropy)
open import NN.Train using (step)
open import Signature.Full using (Σ; eqΣ; printΣ)
open import Testing.Oracle using (⟦_⟧ᴳ)

open import Syntax.Free Σ hiding (Δ)
open import Syntax.Prog Σ
open import Syntax.Free.Subst Linalg Σ using (rename)
open import Data.Nat.Base using (suc) renaming (_*_ to _·_)
import NN.Random as R
import Syntax.Free.Subst R.LI Σ as RS
import Syntax.Free R.LI as F′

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

module _ (cfg : Config) where
  open Config cfg
  open Sizes s fl b c f kh kw ph pw m

  path : String → String
  path f = dir ++ "/" ++ f

  -- The files the program reads.
  inputs : List String
  inputs = List.map path
    ("init_k.csv" ∷ "init_kb.csv" ∷ "init_w.csv" ∷ "init_wb.csv" ∷ "train_x.csv" ∷ "train_y.csv" ∷ [])

  private
    T : Prod → Obj
    T P = Tsr P s

    X Y : Obj
    X = T Input
    Y = T (ι b ⊗ ι m)

    P : Obj
    P = Params

    Ctx : Obj
    Ctx = (((𝟙 × T Kernel) × T (ι f)) × T Dense) × T (ι m)

    params : Ctx ⇒ P
    params = ⟨ ⟨ π₂ ∘ π₁ ∘ π₁ ∘ π₁ , π₂ ∘ π₁ ∘ π₁ ⟩ , ⟨ π₂ ∘ π₁ , π₂ ⟩ ⟩

    lin : ∀ {A C} → A FL.⇒ C → A ⇒ C
    lin = rename (λ g → inj₂ (inj₁ g))

    -- Pixels to [0, 1].
    scale : X ⇒ X
    scale = lin (FL.gen (map s (idᵃ Input ∷ [])
                  (B.gen (inj₂ (Re.div s {fl})) B.∘ B.⟨ B.π₁ , B.gen (inj₁ (const s 255)) B.∘ B.! ⟩))
                 FL.∘ FL.⟨ FL.id , FL.! ⟩)

    loss : (X × Y) × P ⇒ Tsr 𝟏 s
    loss = lin (crossEntropy s fl b m)
           ∘ ⟨ lin (cnn s fl {b} {c} {f} {kh} {kw} {ph} {pw} {m}) ∘ ⟨ scale ∘ π₁ ∘ π₁ , π₂ ⟩ , π₂ ∘ π₁ ⟩

    one : 𝟙 ⇒ Tsr 𝟏 s
    one = lin (FL.gen (map s [] (B.gen (inj₁ (const s 1)))))

    readFrom : ∀ {Γ} → String → ∀ Q → Prog 0 Γ (T Q)
    readFrom f Q = withFile (path f) read (readTᴾ zero Q s) (ret π₂)

    writeTo : ∀ {Γ} → String → ∀ {Q} → Γ ⇒ T Q → Prog 0 Γ 𝟙
    writeTo f {Q} t = withFile (path f) write (printTᴾ (file zero) Q s t) (ret !)

    module _ (st : (X × Y) × P ⇒ P) where
      -- One batch: the next rows of the inputs (handle 1) and targets (0).
      batch : ∀ {Γ} → Prog 2 ((Γ × Index) × P) P
      batch =
        readTᴾ (suc zero) Input s >>=ᴾ
        readTᴾ zero (ι b ⊗ ι m) s >>=ᴾ
        ret (st ∘ ⟨ ⟨ π₂ ∘ π₁ , π₂ ⟩ , π₂ ∘ π₁ ∘ π₁ ⟩)

      epoch : ∀ {Γ} → Prog 0 ((Γ × Index) × P) P
      epoch =
        withFile (path "train_x.csv") read
          (withFile (path "train_y.csv") read (for nb π₂ batch (ret π₂)) (ret π₂))
          (ret π₂)

      -- Initial parameters: read, or generated from a seed (and written).
      start : Maybe ℕ → Prog 0 Ctx (S i32) → Prog 0 𝟙 (S i32)
      start nothing k =
        readFrom "init_k.csv"  Kernel >>=ᴾ
        readFrom "init_kb.csv" (ι f)  >>=ᴾ
        readFrom "init_w.csv"  Dense  >>=ᴾ
        readFrom "init_wb.csv" (ι m)  >>=ᴾ
        k
      start (just sd) k =
        share (he Kernel (suc kh · suc kw · c) ∘ π₁ ∘ keys) (
        share (zeros (ι f)) (
        share (he Dense (suc ph · suc pw · f) ∘ π₂ ∘ keys) (
        share (zeros (ι m)) (
        writeTo "init_k.csv"  (π₂ ∘ π₁ ∘ π₁ ∘ π₁) ⨾
        writeTo "init_kb.csv" (π₂ ∘ π₁ ∘ π₁) ⨾
        writeTo "init_w.csv"  (π₂ ∘ π₁) ⨾
        writeTo "init_wb.csv" π₂ ⨾
        k))))
        where
          keys : ∀ {Γ} → Γ ⇒ R.Key × R.Key
          keys = RS.rename inj₂ (R.split F′.∘ R.key sd)
          he : ∀ Q → ℕ → R.Key ⇒ T Q
          he Q fanIn = RS.rename inj₂ (R.he Q s {fl} fanIn)
          zeros : ∀ {Γ} Q → Γ ⇒ T Q
          zeros Q = lin (FL.gen (map s [] (B.gen (inj₁ (const s 0))))) ∘ !

      train : Prog 0 𝟙 (S i32)
      train =
        start seed (for epochs params epoch (
        writeTo "cnn_k.csv"  (π₁ ∘ π₁ ∘ π₂) ⨾
        writeTo "cnn_kb.csv" (π₂ ∘ π₁ ∘ π₂) ⨾
        writeTo "cnn_w.csv"  (π₁ ∘ π₂ ∘ π₂) ⨾
        writeTo "cnn_wb.csv" (π₂ ∘ π₂ ∘ π₂) ⨾
        ret (gen (inj₁ (inj₁ (inj₁ (const i32 0)))) ∘ !)))

  -- The program, if the loss has a gradient.
  program : Maybe (Prog 0 𝟙 (S i32))
  program = step one loss k d Data.Maybe.Base.>>= λ st → just (train st)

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
               ; nb = 2 ; epochs = 2 ; k = 1 ; d = 4 ; dir = "build/train-cnn" ; seed = nothing }

-- MNIST: 28×28 images, 3×3 kernel with 8 filters (conv 26×26), pooled
-- to 13×13, dense to 10 classes; batch 100, 600 batches per epoch.
mnist : Config
mnist = record { s = f32 ; fl = tt ; b = 100 ; c = 1 ; f = 8 ; kh = 2 ; kw = 2 ; ph = 12 ; pw = 12 ; m = 10
               ; nb = 600 ; epochs = 5 ; k = 1 ; d = 5 ; dir = "build/mnist/trained_cnn" ; seed = just 0 }
