{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Inference for a classifier (M5), as one combinator.
--
-- Given a network (NN.Layer) from batches of b inputs of shape Zx to
-- b rows of m logits, and where its files are, `program` is the Prog
-- that reads dir/x.csv and the parameters (dir/<params><name>.csv, one
-- file per tensor, named by `files`), computes the logits once, and
-- writes dir/<out>logits.csv, their row-wise softmax <out>probs.csv
-- (NN.Softmax) and the predicted classes <out>pred.csv (NN.Argmax).
-- The trainer NN.Loop writes parameters under the same names.
------------------------------------------------------------------------

module NN.Classify where

open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base as List using (List; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.String.Base using (String; _++_)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty using (Obj; 𝟙; Scalar; i32)
open import Linear.Index using (Prod; ι; _⊗_; π₁ⁱ)
open import Signature.Arith using (S; isFloat; const)
open import Signature.Linalg using (Linalg; Tsr)
import Syntax.Free Linalg as FL
open import NN.Layer using (Layer; Par; model)
open import NN.Softmax using (softmaxPF)
open import NN.Argmax using (LI; argmax)
import Syntax.Free LI as FI
open import Signature.Full using (Σ)

open import Syntax.Free Σ hiding (Δ)
open import Syntax.Prog Σ using (Prog)
open import Syntax.Term Σ using (⟨⟩; _,_; op; call)
open import Syntax.Prog.Term Σ
  using (compileᴾ; _>>=_; _>>_; return; value; readFrom; writeTo; Names; names; readAll)
import Syntax.Free.Subst

-- Batches of b inputs of shape Zx, classified into m classes.
module _ (s : Scalar) .(fl : True (isFloat s)) (b : ℕ) (Zx : Prod) (m : ℕ) where
  record Classifier : Set where
    field
      net    : Layer (Tsr (ι b ⊗ Zx) s) (Tsr (ι b ⊗ ι m) s)
      files  : Names (Par net)   -- a name per parameter tensor
      params : String            -- prefix of the parameter files
      out    : String            -- prefix of the output files
      dir    : String

  module _ (c : Classifier) where
    open Classifier c

    path : String → String → String
    path pre f = dir ++ "/" ++ pre ++ f ++ ".csv"

    -- The files the program reads.
    inputs : List String
    inputs = path "" "x" ∷ List.map (path params) (names (Par net) files)

    private
      lin : ∀ {A C} → A FL.⇒ C → A ⇒ C
      lin = Syntax.Free.Subst.rename Linalg Σ (λ g → inj₂ (inj₁ g))

      li : ∀ {A C} → A FI.⇒ C → A ⇒ C
      li = Syntax.Free.Subst.rename LI Σ inj₂

    program : Prog 0 𝟙 (S i32)
    program = compileᴾ do
      x ← readFrom (path "" "x") (ι b ⊗ Zx) s
      p ← readAll (path params) (Par net) files
      y ← value (call (lin (model net)) (x , p))
      writeTo (path out "logits") y
      writeTo (path out "probs") (call (lin (softmaxPF s fl π₁ⁱ _)) (y , ⟨⟩))
      writeTo (path out "pred") (call (li (argmax s fl b m)) y)
      return (op (inj₁ (inj₁ (inj₁ (const i32 0)))) ⟨⟩)
