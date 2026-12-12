{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M5 test: CNN inference (NN.CNN) with weights loaded at run time.
--
-- Like Testing.MLP: the program reads x.csv and the parameters (conv
-- kernel and bias, dense weights and bias; prefixed `cnn_`) from `dir`,
-- and writes cnn_logits.csv and cnn_probs.csv.  `small` is checked by
-- make test-io against the reference world (seeded from disk by the
-- driver); `mnist` by make mnist against NumPy.
------------------------------------------------------------------------

module Testing.CNN where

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
open import NN.CNN using (cnn; module Sizes)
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
    b c f kh kw ph pw m : ℕ
    dir                 : String

module _ (net : Net) where
  open Net net
  open Sizes f32 tt b c f kh kw ph pw m

  path : String → String
  path p = dir ++ "/" ++ p

  -- The files the program reads.
  inputs : List String
  inputs = List.map path ("x.csv" ∷ "cnn_k.csv" ∷ "cnn_kb.csv" ∷ "cnn_w.csv" ∷ "cnn_wb.csv" ∷ [])
    where import Data.List.Base as List

  private
    T : Prod → Obj
    T P = Tsr P f32

    Ctx : Obj
    Ctx = ((((𝟙 × T Input) × T Kernel) × T (ι f)) × T Dense) × T (ι m)

    args : Ctx ⇒ T Input × ((T Kernel × T (ι f)) × (T Dense × T (ι m)))
    args = ⟨ π₂ ∘ π₁ ∘ π₁ ∘ π₁ ∘ π₁
           , ⟨ ⟨ π₂ ∘ π₁ ∘ π₁ ∘ π₁ , π₂ ∘ π₁ ∘ π₁ ⟩ , ⟨ π₂ ∘ π₁ , π₂ ⟩ ⟩ ⟩

    lin : ∀ {A B} → A FL.⇒ B → A ⇒ B
    lin = rename (λ g → inj₂ (inj₁ g))

    li : ∀ {A B} → A FI.⇒ B → A ⇒ B
    li = Syntax.Free.Subst.rename LI Σ inj₂

    logits : Ctx ⇒ T (ι b ⊗ ι m)
    logits = lin (cnn f32 tt {b} {c} {f} {kh} {kw} {ph} {pw} {m}) ∘ args

    -- The logits are computed once and bound (share); these read them.
    Ctx′ : Obj
    Ctx′ = Ctx × T (ι b ⊗ ι m)

    probs : Ctx′ ⇒ T (ι b ⊗ ι m)
    probs = lin (softmaxPF f32 tt π₁ⁱ tt) ∘ ⟨ π₂ , ! ⟩

    -- The predicted class of each row (NN.Argmax).
    pred : Ctx′ ⇒ T (ι b)
    pred = li (argmax f32 tt b m) ∘ π₂

    readFrom : ∀ {Γ} → String → ∀ P → Prog 0 Γ (T P)
    readFrom p P = withFile (path p) read (readTᴾ zero P f32) (ret π₂)

    writeTo : ∀ {Γ} → String → ∀ {P} → Γ ⇒ T P → Prog 0 Γ 𝟙
    writeTo p {P} t = withFile (path p) write (printTᴾ (file zero) P f32 t) (ret !)

  program : Prog 0 𝟙 (S i32)
  program =
    readFrom "x.csv"      Input  >>=ᴾ
    readFrom "cnn_k.csv"  Kernel >>=ᴾ
    readFrom "cnn_kb.csv" (ι f)  >>=ᴾ
    readFrom "cnn_w.csv"  Dense  >>=ᴾ
    readFrom "cnn_wb.csv" (ι m)  >>=ᴾ
    share logits (
    writeTo "cnn_logits.csv" π₂ ⨾
    writeTo "cnn_probs.csv" probs ⨾
    writeTo "cnn_pred.csv" pred ⨾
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
