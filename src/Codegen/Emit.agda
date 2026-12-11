{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- MLIR text emission.
--
-- M1 status: emission is a direct structural recursion over the free
-- syntax.  It is NOT yet presented as a functor: that needs the Code
-- category (fresh names + op lists, equality up to α-renaming), which
-- is milestone M2.  Until then emission does not respect _≈_ by
-- construction (e.g. ⟨ f , g ⟩ emits f's ops before g's).
------------------------------------------------------------------------

module Codegen.Emit where

open import Data.List.Base as List using (List; []; _∷_; reverse; length)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.String.Base as String using (String; _++_; intersperse; unlines)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)

open import Syntax.Ty
open import Syntax.Sig using (Sig; _⊕_)
import Syntax.Free as Free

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
showTy (tensor ns s) = "tensor<" ++ dims ns ++ showScalar s ++ ">"
  where
    dims : List ℕ → String
    dims []       = ""
    dims (n ∷ ns) = show n ++ "x" ++ dims ns

commaSep : List String → String
commaSep = intersperse ", "

------------------------------------------------------------------------
-- The emission monad: a fresh-name counter and the emitted lines
-- (kept in reverse order).

record St : Set where
  constructor st
  field
    next  : ℕ
    lines : List String

M : Set → Set
M A = St → A × St

return : ∀ {A} → A → M A
return a s = a , s

infixl 1 _>>=_
_>>=_ : ∀ {A B} → M A → (A → M B) → M B
(m >>= k) s with m s
... | a , s′ = k a s′

line : String → M ⊤
line l (st n ls) = tt , st n (l ∷ ls)

fresh : M String
fresh (st n ls) = ("%v" ++ show n) , st (suc n) ls

------------------------------------------------------------------------
-- SSA values carried by an object

Val : Obj → Set
Val 𝟙       = ⊤
Val (‵ _)   = String
Val (A ⊗ B) = Val A × Val B

flatten : (A : Obj) → Val A → List String
flatten 𝟙       _         = []
flatten (‵ _)   v         = v ∷ []
flatten (A ⊗ B) (a , b)   = flatten A a List.++ flatten B b

freshVal : (A : Obj) → M (Val A)
freshVal 𝟙       = return tt
freshVal (‵ _)   = fresh
freshVal (A ⊗ B) = freshVal A >>= λ a → freshVal B >>= λ b → return (a , b)

-- How each generator of a signature is emitted.
EmitGen : Sig → Set
EmitGen Σ = ∀ {A B} → Σ A B → Val A → M (Val B)

-- Emitters combine along sums of signatures.
_⊕ᴱ_ : ∀ {Σ₁ Σ₂} → EmitGen Σ₁ → EmitGen Σ₂ → EmitGen (Σ₁ ⊕ Σ₂)
(e₁ ⊕ᴱ e₂) (inj₁ s) = e₁ s
(e₁ ⊕ᴱ e₂) (inj₂ s) = e₂ s

------------------------------------------------------------------------
-- Emitting morphisms and modules

module Emit {Σ : Sig} (emitGen : EmitGen Σ) where
  open Free Σ

  emit : ∀ {A B} → A ⇒ B → Val A → M (Val B)
  emit id          v       = return v
  emit (f ∘ g)     v       = emit g v >>= emit f
  emit (gen s)     v       = emitGen s v
  emit !           _       = return tt
  emit π₁          (a , _) = return a
  emit π₂          (_ , b) = return b
  emit ⟨ f , g ⟩   v       = emit f v >>= λ a → emit g v >>= λ b → return (a , b)

  data TopDecl : Set where
    rawTop : String → TopDecl
    func   : String → (A B : Obj) → A ⇒ B → TopDecl

  private
    args : (A : Obj) → ℕ → Val A × ℕ
    args 𝟙       n = tt , n
    args (‵ _)   n = ("%arg" ++ show n) , suc n
    args (A ⊗ B) n with args A n
    ... | a , n′ with args B n′
    ... | b , n″ = (a , b) , n″

    typed : List String → List Ty → List String
    typed (x ∷ xs) (t ∷ ts) = (x ++ ": " ++ showTy t) ∷ typed xs ts
    typed _        _        = []

    indent : String → String
    indent l = "  " ++ l

  renderFunc : String → (A B : Obj) → A ⇒ B → List String
  renderFunc name A B f with args A 0
  ... | a , _ with emit f a (st 0 [])
  ... | b , st _ body =
    let outs    = flatten B b
        outTys  = commaSep (List.map showTy (leaves B))
        ret     = if0 outs "func.return" ("func.return " ++ commaSep outs ++ " : " ++ outTys)
    in ("func.func @" ++ name ++ "(" ++ commaSep (typed (flatten A a) (leaves A)) ++ ") -> (" ++ outTys ++ ") {")
       ∷ List.map indent (reverse body List.++ ret ∷ [])
       List.++ "}" ∷ []
    where
      if0 : List String → String → String → String
      if0 [] x _ = x
      if0 _  _ y = y

  renderTop : TopDecl → List String
  renderTop (rawTop s)     = s ∷ []
  renderTop (func n A B f) = renderFunc n A B f

  render : List TopDecl → String
  render ds = unlines (List.concatMap renderTop ds) ++ "\n"
