{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M5 test: MLP inference with weights loaded at run time.
--
-- For a network of sizes batch b, input n, hidden h, output m, whose
-- files are in `dir` (x.csv, w1.csv, b1.csv, w2.csv, b2.csv, written
-- before the program runs), the program reads them, then writes the
-- logits (NN.MLP.mlp₂) and their row-wise softmax to logits.csv and
-- probs.csv.
--
-- `expectedIn files` is the reference world, starting from the given
-- input files: the driver reads them from disk (Driver.Main), so the
-- reference handler sees the same inputs as the executable.
------------------------------------------------------------------------

module Testing.MLP where

open import Data.Fin.Base using (zero)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.String.Base using (String; _++_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)

open import Syntax.Ty
open import Syntax.Sig using (Sig; _⊕_)
open import Linear.Index using (Prod; ι; _⊗_; π₁ⁱ)
open import Signature.Arith using (const; S)
open import Signature.Real using (Body; printBody)
import Signature.Real
open import Signature.Cmp as Cmp using (Cmp; printCmp)
open import Signature.Linalg using (Linalg; Tsr; printLinalg)
import Signature.Linalg
open import Codegen.Emit using (_⊕ᴱ_)
open import NN.MLP using (mlp₂)
open import NN.Softmax using (softmaxPF)
import Syntax.Free Linalg as FL

open import Testing.Oracle using (Σ; ⟦_⟧ᴳ; eqΣ)

open import Syntax.Free Σ hiding (Δ)
open import Syntax.Prog Σ
open import Syntax.Free.Subst Linalg Σ using (rename)
import Syntax.Free.Subst
open import NN.Argmax using (LI; argmax)
import Syntax.Free LI as FI
open import Signature.Iota using (printIota)

record Net : Set where
  field
    b n h m : ℕ
    dir     : String

module _ (net : Net) where
  open Net net

  path : String → String
  path f = dir ++ "/" ++ f

  -- The files the program reads.
  inputs : List String
  inputs = List.map path ("x.csv" ∷ "w1.csv" ∷ "b1.csv" ∷ "w2.csv" ∷ "b2.csv" ∷ [])
    where import Data.List.Base as List

  private
    T : Prod → Obj
    T P = Tsr P f32

    Ctx : Obj
    Ctx = ((((𝟙 × T (ι b ⊗ ι n)) × T (ι n ⊗ ι h)) × T (ι h)) × T (ι h ⊗ ι m)) × T (ι m)

    -- The batch and the parameters, from the context.
    args : Ctx ⇒ T (ι b ⊗ ι n) × ((T (ι n ⊗ ι h) × T (ι h)) × (T (ι h ⊗ ι m) × T (ι m)))
    args = ⟨ π₂ ∘ π₁ ∘ π₁ ∘ π₁ ∘ π₁
           , ⟨ ⟨ π₂ ∘ π₁ ∘ π₁ ∘ π₁ , π₂ ∘ π₁ ∘ π₁ ⟩ , ⟨ π₂ ∘ π₁ , π₂ ⟩ ⟩ ⟩

    lin : ∀ {A B} → A FL.⇒ B → A ⇒ B
    lin = rename (λ g → inj₂ (inj₁ g))

    li : ∀ {A B} → A FI.⇒ B → A ⇒ B
    li = Syntax.Free.Subst.rename LI Σ inj₂

    logits : Ctx ⇒ T (ι b ⊗ ι m)
    logits = lin (mlp₂ f32 tt b n h m) ∘ args

    -- The logits are computed once and bound (share); these read them.
    Ctx′ : Obj
    Ctx′ = Ctx × T (ι b ⊗ ι m)

    probs : Ctx′ ⇒ T (ι b ⊗ ι m)
    probs = lin (softmaxPF f32 tt π₁ⁱ tt) ∘ ⟨ π₂ , ! ⟩

    -- The predicted class of each row (NN.Argmax).
    pred : Ctx′ ⇒ T (ι b)
    pred = li (argmax f32 tt b m) ∘ π₂

    readFrom : ∀ {Γ} → String → ∀ P → Prog 0 Γ (T P)
    readFrom f P = withFile (path f) read (readTᴾ zero P f32) (ret π₂)

    writeTo : ∀ {Γ} → String → ∀ {P} → Γ ⇒ T P → Prog 0 Γ 𝟙
    writeTo f {P} t = withFile (path f) write (printTᴾ (file zero) P f32 t) (ret !)

  program : Prog 0 𝟙 (S i32)
  program =
    readFrom "x.csv"  (ι b ⊗ ι n) >>=ᴾ
    readFrom "w1.csv" (ι n ⊗ ι h) >>=ᴾ
    readFrom "b1.csv" (ι h)       >>=ᴾ
    readFrom "w2.csv" (ι h ⊗ ι m) >>=ᴾ
    readFrom "b2.csv" (ι m)       >>=ᴾ
    share logits (
    writeTo "logits.csv" π₂ ⨾
    writeTo "probs.csv" probs ⨾
    writeTo "pred.csv" pred ⨾
    ret (gen (inj₁ (inj₁ (inj₁ (const i32 0)))) ∘ !))

------------------------------------------------------------------------

open import Codegen.Prog ((printBody ⊕ᴱ printCmp) ⊕ᴱ (printLinalg ⊕ᴱ printIota)) eqΣ using () renaming (program to emitProgram)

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
