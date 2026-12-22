{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The training loop (M6), as one combinator.
--
-- Given a network (NN.Layer), an input preprocessing, a loss on
-- predictions and targets, an optimiser (NN.Train) and where the files
-- are, `program` is the Prog that:
--
--   1. reads the initial parameters (dir/<init><name>.csv, one file per
--      tensor, named by `names`) or, given a seed, generates them with
--      the network's initialiser from key seed and writes them there;
--   2. reads the training set into memory once: train_x.csv (nb·b
--      inputs, preprocessed in the program) and train_y.csv (targets);
--   3. for each epoch e, shuffles: with the epoch's key
--      k_e = foldIn e (foldIn 2 (key shuffle)), batch j is the rows
--      σ_{k_e} (j·b + i), i < b (NN.Random.permutationRow, fetched by
--      Signature.Iota's gather), and takes one optimiser step per batch
--      on the batch's loss, its gradient from grad (the gather is
--      outside the differentiated step);
--   4. writes the trained parameters to dir/<out><name>.csv.
--
-- The loop state is the parameters and the optimiser's state (SGD: 𝟙,
-- which has no SSA values, so nothing is carried for it).
------------------------------------------------------------------------

module NN.Loop where

open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Maybe.Base as Maybe using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; suc; pred) renaming (_*_ to _·_)
open import Data.String.Base using (String; _++_)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty using (Obj; 𝟙; _×_; Scalar; i32; index)
open import Linear.Index using (Prod; 𝟏; ι; _⊗_)
open import Linear.Index.Affine using (idᵃ)
open import Signature.Arith using (S; isFloat; const)
open import Signature.Real using (Body)
import Signature.Real as Re
open import Signature.Linalg using (Linalg; Tsr; map; []; _∷_)
import Syntax.Free Body as B
import Syntax.Free Linalg as FL
open import NN.Layer using (Layer; Par; init; model)
open import NN.Train using (Optimiser; State; state₀; step)
open import Signature.Full using (Σ)
open import Signature.Cmp using (cast)
open import Signature.Iota using (gather; scalarᵀ)

open import Syntax.Free Σ hiding (Δ)
open import Syntax.Prog Σ using (Prog; Index)
open import Syntax.Term Σ using (Tm; ε; ⟨⟩; _,_; fst; snd; op; call)
open import Syntax.Prog.Term Σ
  using (Pg; compileᴾ; _>>=_; _>>_; return; value; block; for; readFrom; Names; names; readAll; writeAll)
open import Syntax.Free.Subst Linalg Σ using (rename)
import NN.Random as R
import Syntax.Free.Subst R.LI Σ as RS
import Syntax.Free R.LI as F′

-- Divide every entry by n (pixels to [0, 1] with n = 255).
divideBy : ∀ s .(fl : True (isFloat s)) Z → ℕ → Tsr Z s FL.⇒ Tsr Z s
divideBy s fl Z n =
  FL.gen (map s (idᵃ Z ∷ [])
    (B.gen (inj₂ (Re.div s {fl})) B.∘ B.⟨ B.π₁ , B.gen (inj₁ (const s n)) B.∘ B.! ⟩))
  FL.∘ FL.⟨ FL.id , FL.! ⟩

-- Batches of b inputs of shape Zx and targets of shape Zy.
module _ (s : Scalar) .(fl : True (isFloat s)) (b : ℕ) (Zx Zy : Prod) where
  private
    X Y : Obj
    X = Tsr (ι b ⊗ Zx) s
    Y = Tsr (ι b ⊗ Zy) s

  -- The network's prediction on a batch of inputs, preprocessed.
  predᴾ : (net : Layer X Y) → X FL.⇒ X → (X × Y) × Par net ⇒ Y
  predᴾ net prep = rename (λ g → inj₂ (inj₁ g)) (model net)
    ∘ ⟨ rename (λ g → inj₂ (inj₁ g)) prep ∘ π₁ ∘ π₁ , π₂ ⟩

  -- What training differentiates: the loss of the prediction against the
  -- targets (NN.MLP.Deriv and NN.CNN.Deriv are about this).
  lossᴾ : (net : Layer X Y) → X FL.⇒ X → Y × Y FL.⇒ Tsr 𝟏 s → (X × Y) × Par net ⇒ Tsr 𝟏 s
  lossᴾ net prep loss = rename (λ g → inj₂ (inj₁ g)) loss ∘ ⟨ predᴾ net prep , π₂ ∘ π₁ ⟩

  -- The seed of its gradient.
  one : 𝟙 ⇒ Tsr 𝟏 s
  one = rename (λ g → inj₂ (inj₁ g)) (FL.gen (map s [] (B.gen (inj₁ (const s 1)))))

  record Task : Set where
    field
      net       : Layer X Y
      prep      : X FL.⇒ X                -- of the inputs
      loss      : Y × Y FL.⇒ Tsr 𝟏 s      -- prediction, target
      optimiser : Optimiser (Par net)
      files     : Names (Par net)          -- a name per parameter tensor
      initial   : String                   -- prefix of the initial files
      trained   : String                   -- prefix of the trained files
      dir       : String
      nb epochs : ℕ                        -- batches per epoch, epochs
      seed      : Maybe ℕ                  -- initialise from this key, or read
      shuffle   : ℕ                        -- the seed of the shuffles

  module _ (task : Task) where
    open Task task

    private
      P Opt : Obj
      P   = Par net
      Opt = State optimiser

    path : String → String → String
    path pre f = dir ++ "/" ++ pre ++ f ++ ".csv"

    -- The files the program reads.
    inputs : List String
    inputs = List.map (path initial) (names P files)
             List.++ path "" "train_x" ∷ path "" "train_y" ∷ []

    private
      lin : ∀ {A C} → A FL.⇒ C → A ⇒ C
      lin = rename (λ g → inj₂ (inj₁ g))

      r : ∀ {A C} → A F′.⇒ C → A ⇒ C
      r = RS.rename inj₂

      -- The training set, in memory: nb·b rows.
      N′ : ℕ
      N′ = pred (nb · b)

      -- An index (loop counter) as a rank-0 i32 tensor.
      asT : ∀ {Γ} → Tm Γ Index → Tm Γ R.Key
      asT i = op (inj₂ (inj₂ (scalarᵀ i32))) (op (inj₁ (inj₂ (cast index i32))) i)

      -- Rows idx of a data set.
      rowsOf : ∀ {Γ} Z → Tm Γ (Tsr (ι (suc N′) ⊗ Z) s) → Tm Γ (Tsr (ι b) i32) → Tm Γ (Tsr (ι b ⊗ Z) s)
      rowsOf Z xs idx = op (inj₂ (inj₂ (gather s i32 N′ (ι b) Z))) (xs , idx)

      module _ (st : (X × Y) × (P × Opt) ⇒ P × Opt) where
        -- Initial parameters: read, or generated from a seed (and written).
        start : Maybe ℕ → Pg 0 ε P
        start nothing = do
          p ← readAll (path initial) P files
          return p
        start (just sd) = do
          p ← value (call (r (init net F′.∘ R.key sd)) ⟨⟩)
          writeAll (path initial) P files p
          return p

        train : Pg 0 ε (S i32)
        train = do
          p₀ ← block (start seed)
          xs ← readFrom (path "" "train_x") (ι (suc N′) ⊗ Zx) s
          ys ← readFrom (path "" "train_y") (ι (suc N′) ⊗ Zy) s
          q ← for epochs (p₀ , call (state₀ optimiser) ⟨⟩) λ e q → do
            ke ← value (call (r R.foldInᵀ) (call (r (R.foldIn 2 F′.∘ R.key shuffle)) ⟨⟩ , asT e))
            q′ ← for nb q λ j q → do
              idx ← value (call (r (R.permutationRow nb b R.shuffleRounds)) (ke , asT j))
              return (call st ((rowsOf Zx xs idx , rowsOf Zy ys idx) , q))
            return q′
          writeAll (path trained) P files (fst q)
          return (op (inj₁ (inj₁ (inj₁ (const i32 0)))) ⟨⟩)

    -- The program, if the loss has a gradient.
    program : Maybe (Prog 0 𝟙 (S i32))
    program = Maybe.map (λ st → compileᴾ (train st)) (step one (lossᴾ net prep loss) optimiser)
