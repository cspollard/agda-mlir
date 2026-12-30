{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- MLIR text emission.
--
-- Programs are compiled by the code-generation functor
-- (Codegen.Functor) to SSA blocks; this module only prints blocks.
-- Generators print themselves given the SSA names of their operands
-- and results (PrintGen); the printer chooses result names.
------------------------------------------------------------------------

module Codegen.Emit where

open import Data.List.Base as List using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Function.Base using (case_of_)
open import Data.String.Base as String using (String; _++_; intersperse; unlines)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Linear.Prod using (dimsᴾ)
open import Syntax.Sig using (Sig; _⊕_)
import Syntax.Free as Free

------------------------------------------------------------------------
-- NB: Agda's `let` is substitution, not sharing (`let x = e in x + x`
-- runs e twice when compiled).  Bind intermediate results with
-- `case e of λ x → …` (an application, which the backend shares).

------------------------------------------------------------------------
-- Printing types

showScalar : Scalar → String
showScalar i1    = "i1"
showScalar i32   = "i32"
showScalar i64   = "i64"
showScalar index = "index"
showScalar f32   = "f32"
showScalar f64   = "f64"

showTy : Ty → String
showTy (scalar s)    = showScalar s
showTy (tensor S s) = "tensor<" ++ dims (dimsᴾ S) ++ showScalar s ++ ">"
  where
    dims : List ℕ → String
    dims []       = ""
    dims (n ∷ ns) = show n ++ "x" ++ dims ns

commaSep : List String → String
commaSep = intersperse ", "

------------------------------------------------------------------------
-- SSA names for the leaves of an object

Names : Obj → Set
Names = All (λ _ → String)

-- The names, in leaf order.
names : ∀ {A} → Names A → List String
names ⟨⟩      = []
names (‵ x)   = x ∷ []
names (a , b) = names a List.++ names b

-- Fresh names with a given prefix, numbered from n.
freshNames : String → (A : Obj) → ℕ → Names A ∧ ℕ
freshNames p 𝟙       n = ⟨⟩ , n
freshNames p (‵ _)   n = ‵ (p ++ show n) , suc n
freshNames p (A × B) n =
  case freshNames p A n of λ (a , n′) →
  case freshNames p B n′ of λ (b , n″) →
  (a , b) , n″

-- How each generator of a signature prints, given its operand and
-- result names.  May produce several lines.
PrintGen : Sig → Set
PrintGen Σ = ∀ {A B} → Σ A B → Names A → Names B → List String

-- Printers combine along sums of signatures.
_⊕ᴱ_ : ∀ {Σ₁ Σ₂} → PrintGen Σ₁ → PrintGen Σ₂ → PrintGen (Σ₁ ⊕ Σ₂)
(e₁ ⊕ᴱ e₂) (inj₁ s) = e₁ s
(e₁ ⊕ᴱ e₂) (inj₂ s) = e₂ s

------------------------------------------------------------------------
-- Printing blocks and modules

module Emit {Σ : Sig} (printGen : PrintGen Σ) where
  open Free Σ using (_⇒_)
  open import Codegen.Block Σ
  open import Codegen.Functor Σ using (emit)

  -- Print a block whose variables are named by ρ; fresh result names
  -- are numbered from n.  Returns the body lines and the results.
  -- printBlockWith p: fresh names are p0, p1, … (regions use their
  -- own prefix, so their names cannot clash with the enclosing ones).
  printBlockWith : String → ∀ {Γ C} → Block Γ C → Γ ⇛ (λ _ → String) → ℕ → List String ∧ Names C
  printBlockWith p (ret v)            ρ n = [] , mapAll ρ v
  printBlockWith p (op {A} {B} s x k) ρ n =
    case freshNames p B n of λ (out , n′) →
    case printBlockWith p k (ext ρ out) n′ of λ (body , res) →
    printGen s (mapAll ρ x) out List.++ body , res

  printBlock : ∀ {Γ C} → Block Γ C → Γ ⇛ (λ _ → String) → ℕ → List String ∧ Names C
  printBlock = printBlockWith "%v"

  data TopDecl : Set where
    rawTop     : String → TopDecl
    func       : String → (A B : Obj) → A ⇒ B → TopDecl
    code       : String → (A B : Obj) → Code A B → TopDecl   -- already emitted (e.g. optimised)
    kernel     : String → (A B : Obj) → A ⇒ B → TopDecl      -- standalone C-ABI kernel (llvm.emit_c_interface)
    kernelCode : String → (A B : Obj) → Code A B → TopDecl   -- already emitted C-ABI kernel

  private
    typed : List String → List Ty → List String
    typed (x ∷ xs) (t ∷ ts) = (x ++ ": " ++ showTy t) ∷ typed xs ts
    typed _        _        = []

    indent : String → String
    indent l = "  " ++ l

    if0 : List String → String → String → String
    if0 [] x _ = x
    if0 _  _ y = y

    renderCodeWith : String → String → (A B : Obj) → Code A B → List String
    renderCodeWith attrs name A B c =
      case freshNames "%arg" A 0 of λ (a , _) →
      case printBlock c (ext ε a) 0 of λ (body , res) →
      case commaSep (List.map showTy (leaves B)) of λ outTys →
      ("func.func @" ++ name ++ "(" ++ commaSep (typed (names a) (leaves A)) ++ ") -> (" ++ outTys ++ ")" ++ attrs ++ " {")
      ∷ List.map indent (body List.++ returnLine (names res) outTys ∷ [])
      List.++ "}" ∷ []
      where
        returnLine : List String → String → String
        returnLine outs outTys = if0 outs "func.return" ("func.return " ++ commaSep outs ++ " : " ++ outTys)

  renderCode : String → (A B : Obj) → Code A B → List String
  renderCode = renderCodeWith ""

  renderKernel : String → (A B : Obj) → Code A B → List String
  renderKernel = renderCodeWith " attributes { llvm.emit_c_interface }"

  renderTop : TopDecl → List String
  renderTop (rawTop s)           = s ∷ []
  renderTop (func n A B f)       = renderCode n A B (emit f)
  renderTop (code n A B c)       = renderCode n A B c
  renderTop (kernel n A B f)     = renderKernel n A B (emit f)
  renderTop (kernelCode n A B c) = renderKernel n A B c

  render : List TopDecl → String
  render ds = unlines (List.concatMap renderTop ds) ++ "\n"
