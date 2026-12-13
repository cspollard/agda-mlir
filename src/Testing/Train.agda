{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Training a two-layer MLP with minibatch SGD (M6), as a Prog.
--
-- The program reads initial parameters (init_w1.csv, init_b1.csv,
-- init_w2.csv, init_b2.csv) or, given a seed, generates them (He
-- initialisation, NN.Random.he, from the keys split from the seed:
-- w1 from the first, w2 from the second; zero biases) and writes them
-- to those files; then reads the training inputs (train_x.csv: nb·b
-- rows of pixel values, scaled by 1/255 in the program) and one-hot
-- targets (train_y.csv) into memory once, and for each epoch e shuffles
-- them: with the epoch's key k_e = foldIn e (foldIn 2 (key shuffle))
-- (the third child of the shuffle seed; the epoch number becomes data
-- by cast and scalarᵀ), batch j consists of the rows σ_{k_e} (j·b + i),
-- i < b (NN.Random.permutationRow: a Feistel permutation of the nb·b
-- rows on Z_nb × Z_b, 8 rounds), fetched by the data-dependent gather
-- (Signature.Iota); for each of the nb batches it takes one SGD step on
-- the batch's mean softmax cross-entropy (NN.Loss), with the gradient
-- from AD.Full (the gather is outside the differentiated step).  It
-- writes the trained parameters as w1.csv, b1.csv, w2.csv, b2.csv,
-- which the inference program (Testing.MLP) reads.
--
-- `small` (f64, initial parameters read) is checked against the
-- reference handler by make test-io; `mnist` (f32, He initialisation
-- from seed 0) trains on MNIST (make mnist-train).
------------------------------------------------------------------------

module Testing.Train where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Fin.Base using (zero)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Nat.Base using (ℕ; suc; pred) renaming (_*_ to _·_)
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
open import NN.MLP using (mlp₂)
open import NN.Loss using (crossEntropy)
open import NN.Train using (step)
open import Signature.Full using (Σ; eqΣ; printΣ)
open import Signature.Cmp using (cast)
open import Signature.Iota using (gather; scalarᵀ)
open import Testing.Oracle using (⟦_⟧ᴳ)

open import Syntax.Free Σ hiding (Δ)
open import Syntax.Prog Σ
open import Syntax.Free.Subst Linalg Σ using (rename)
import NN.Random as R
import Syntax.Free.Subst R.LI Σ as RS
import Syntax.Free R.LI as F′

record Config : Set where
  field
    s            : Scalar
    fl           : True (isFloat s)
    b n h m      : ℕ      -- batch, inputs, hidden, classes
    nb epochs    : ℕ      -- batches per epoch, epochs
    k d          : ℕ      -- learning rate k/d
    dir          : String
    seed         : Maybe ℕ  -- He initialisation from this key, or read init_*.csv
    shuffle      : ℕ        -- the seed of the per-epoch shuffles

module _ (cfg : Config) where
  open Config cfg

  path : String → String
  path f = dir ++ "/" ++ f

  -- The files the program reads.
  inputs : List String
  inputs = List.map path
    ("init_w1.csv" ∷ "init_b1.csv" ∷ "init_w2.csv" ∷ "init_b2.csv" ∷ "train_x.csv" ∷ "train_y.csv" ∷ [])

  private
    T : Prod → Obj
    T P = Tsr P s

    X Y : Obj
    X = T (ι b ⊗ ι n)
    Y = T (ι b ⊗ ι m)

    P : Obj
    P = (T (ι n ⊗ ι h) × T (ι h)) × (T (ι h ⊗ ι m) × T (ι m))

    Ctx : Obj
    Ctx = (((𝟙 × T (ι n ⊗ ι h)) × T (ι h)) × T (ι h ⊗ ι m)) × T (ι m)

    params : Ctx ⇒ P
    params = ⟨ ⟨ π₂ ∘ π₁ ∘ π₁ ∘ π₁ , π₂ ∘ π₁ ∘ π₁ ⟩ , ⟨ π₂ ∘ π₁ , π₂ ⟩ ⟩

    lin : ∀ {A C} → A FL.⇒ C → A ⇒ C
    lin = rename (λ g → inj₂ (inj₁ g))

    -- Pixels to [0, 1].
    scale : X ⇒ X
    scale = lin (FL.gen (map s (idᵃ _ ∷ [])
                  (B.gen (inj₂ (Re.div s {fl})) B.∘ B.⟨ B.π₁ , B.gen (inj₁ (const s 255)) B.∘ B.! ⟩))
                 FL.∘ FL.⟨ FL.id , FL.! ⟩)

    loss : (X × Y) × P ⇒ Tsr 𝟏 s
    loss = lin (crossEntropy s fl b m)
           ∘ ⟨ lin (mlp₂ s fl b n h m) ∘ ⟨ scale ∘ π₁ ∘ π₁ , π₂ ⟩ , π₂ ∘ π₁ ⟩

    one : 𝟙 ⇒ Tsr 𝟏 s
    one = lin (FL.gen (map s [] (B.gen (inj₁ (const s 1)))))

    readFrom : ∀ {Γ} → String → ∀ Q → Prog 0 Γ (T Q)
    readFrom f Q = withFile (path f) read (readTᴾ zero Q s) (ret π₂)

    writeTo : ∀ {Γ} → String → ∀ {Q} → Γ ⇒ T Q → Prog 0 Γ 𝟙
    writeTo f {Q} t = withFile (path f) write (printTᴾ (file zero) Q s t) (ret !)

    -- The training set, in memory: nb·b rows.
    N′ : ℕ
    N′ = pred (nb · b)

    XS YS : Obj
    XS = T (ι (suc N′) ⊗ ι n)
    YS = T (ι (suc N′) ⊗ ι m)

    r : ∀ {A C} → A F′.⇒ C → A ⇒ C
    r = RS.rename inj₂

    -- An index (loop counter) as a rank-0 i32 tensor.
    asT : ∀ {Γ} → Γ ⇒ Index → Γ ⇒ R.Key
    asT f = gen (inj₂ (inj₂ (scalarᵀ i32))) ∘ gen (inj₁ (inj₂ (cast index i32))) ∘ f

    -- Rows idx of a data set.
    rowsOf : ∀ {Γ} k → Γ ⇒ T (ι (suc N′) ⊗ ι k) → Γ ⇒ Tsr (ι b) i32 → Γ ⇒ T (ι b ⊗ ι k)
    rowsOf k xs idx = gen (inj₂ (inj₂ (gather s i32 N′ (ι b) (ι k)))) ∘ ⟨ xs , idx ⟩

    module _ (st : (X × Y) × P ⇒ P) where
      -- Batch j of the epoch: rows σ (j·b + i) of the data (context:
      -- data, epoch, its key, batch j, parameters).
      batch : ∀ {C} → Prog 0 (((((((C × XS) × YS) × Index) × P) × R.Key) × Index) × P) P
      batch =
        share (r (R.permutationRow nb b R.shuffleRounds) ∘ ⟨ π₂ ∘ π₁ ∘ π₁ , asT (π₂ ∘ π₁) ⟩) (
        ret (st ∘ ⟨ ⟨ rowsOf n (π₂ ∘ π₁ ∘ π₁ ∘ π₁ ∘ π₁ ∘ π₁ ∘ π₁ ∘ π₁) π₂
                    , rowsOf m (π₂ ∘ π₁ ∘ π₁ ∘ π₁ ∘ π₁ ∘ π₁ ∘ π₁) π₂ ⟩
                  , π₂ ∘ π₁ ⟩))

      -- Epoch e: its key, then nb batches.
      epoch : ∀ {C} → Prog 0 ((((C × XS) × YS) × Index) × P) P
      epoch =
        share (r R.foldInᵀ ∘ ⟨ r (R.foldIn 2 F′.∘ R.key shuffle) , asT (π₂ ∘ π₁) ⟩) (
        for nb (π₂ ∘ π₁) batch (ret π₂))

      -- Initial parameters: read, or generated from a seed (and written).
      start : Maybe ℕ → Prog 0 Ctx (S i32) → Prog 0 𝟙 (S i32)
      start nothing k =
        readFrom "init_w1.csv" (ι n ⊗ ι h) >>=ᴾ
        readFrom "init_b1.csv" (ι h)       >>=ᴾ
        readFrom "init_w2.csv" (ι h ⊗ ι m) >>=ᴾ
        readFrom "init_b2.csv" (ι m)       >>=ᴾ
        k
      start (just sd) k =
        share (he (ι n ⊗ ι h) n ∘ π₁ ∘ keys) (
        share (zeros (ι h)) (
        share (he (ι h ⊗ ι m) h ∘ π₂ ∘ keys) (
        share (zeros (ι m)) (
        writeTo "init_w1.csv" (π₂ ∘ π₁ ∘ π₁ ∘ π₁) ⨾
        writeTo "init_b1.csv" (π₂ ∘ π₁ ∘ π₁) ⨾
        writeTo "init_w2.csv" (π₂ ∘ π₁) ⨾
        writeTo "init_b2.csv" π₂ ⨾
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
        start seed (
        readFrom "train_x.csv" (ι (suc N′) ⊗ ι n) >>=ᴾ
        readFrom "train_y.csv" (ι (suc N′) ⊗ ι m) >>=ᴾ
        for epochs (params ∘ π₁ ∘ π₁) epoch (
        writeTo "w1.csv" (π₁ ∘ π₁ ∘ π₂) ⨾
        writeTo "b1.csv" (π₂ ∘ π₁ ∘ π₂) ⨾
        writeTo "w2.csv" (π₁ ∘ π₂ ∘ π₂) ⨾
        writeTo "b2.csv" (π₂ ∘ π₂ ∘ π₂) ⨾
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

small : Config
small = record { s = f64 ; fl = tt ; b = 2 ; n = 6 ; h = 5 ; m = 3 ; nb = 3 ; epochs = 2
               ; k = 1 ; d = 2 ; dir = "build/train" ; seed = nothing ; shuffle = 5 }

mnist : Config
mnist = record { s = f32 ; fl = tt ; b = 100 ; n = 784 ; h = 128 ; m = 10 ; nb = 600 ; epochs = 5
               ; k = 1 ; d = 2 ; dir = "build/mnist/trained" ; seed = just 0 ; shuffle = 0 }
