{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- MLIR for effectful programs (Syntax.Prog).
--
-- The codegen handler: a program becomes the body of @main, in program
-- order.  Pure steps go through the code-generation functor (emit)
-- and the block printer; I/O commands become `func.call @rt_*`
-- (runtime/rt.c); for / if / while become scf.for / scf.if /
-- scf.while, whose regions see the enclosing SSA names; a file scope
-- is rt_open … rt_close around its body.  String literals become
-- (deduplicated) llvm.mlir.global constants.
--
-- Generation runs in a state-and-output monad G: the state numbers
-- fresh names and collects string globals; the output is MLIR lines.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.DecEq using (Dec₂)
open import Codegen.Emit using (PrintGen)

module Codegen.Prog {Σ : Sig} (printGen : PrintGen Σ) (eqᴳ : Dec₂ Σ) where

open import Codegen.CSE Σ eqᴳ using (cseC)

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; not)
open import Data.Char.Base as Char using (Char)
open import Data.List.Base as List using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _<ᵇ_; _≡ᵇ_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧′_)
open import Data.String.Base as String using (String; unlines) renaming (_++_ to _⊕_)
open import Data.String.Properties using (_==_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Linear.Prod using (dimsᴾ; ι; _⊗_)
open import Function.Base using (case_of_)

open import Syntax.Ty hiding (lookup)
open import Syntax.Free Σ using (_⇒_)
open import Syntax.Prog Σ
open import Codegen.Emit using (Names; names; freshNames; showTy; showScalar; commaSep; module Emit)
open import Codegen.Block Σ using (ext; ε)
open import Codegen.Functor Σ using (emit)
open import Linear.NatDiv using (_/′_; _%′_)

open Emit printGen using (printBlockWith)

private
  variable
    H : ℕ
    Γ X Y B : Obj

------------------------------------------------------------------------
-- The generation monad

record St : Set where
  constructor st
  field
    next : ℕ                        -- fresh-name counter
    strs : List (String ∧′ String)  -- (literal, global name), newest first

G : Set → Set
G A = St → List String ∧′ A ∧′ St

private
  infixl 1 _>>=_ _>>_
  return : ∀ {A} → A → G A
  return a σ = [] , a , σ

  _>>=_ : ∀ {A B} → G A → (A → G B) → G B
  (m >>= f) σ =
    case m σ of λ (ls , a , σ′) →
    case f a σ′ of λ (ls′ , b , σ″) →
    ls ++ ls′ , b , σ″

  _>>_ : ∀ {A B} → G A → G B → G B
  m >> n = m >>= λ _ → n

  out : List String → G ⊤
  out ls σ = ls , tt , σ

  line : String → G ⊤
  line l = out (l ∷ [])

  fresh : G String
  fresh (st n ss) = [] , show n , st (suc n) ss

  -- Run m, returning its lines instead of emitting them.
  capture : ∀ {A} → G A → G (List String ∧′ A)
  capture m σ = case m σ of λ (ls , a , σ′) → [] , (ls , a) , σ′

  indent : List String → List String
  indent = List.map ("  " ⊕_)

------------------------------------------------------------------------
-- String literals

private
  hexDigit : ℕ → String
  hexDigit n = String.fromChar (Char.fromℕ (if n <ᵇ 10 then 48 + n else 55 + n))

  hex : ℕ → String
  hex b = "\\" ⊕ hexDigit (b /′ 16) ⊕ hexDigit (b %′ 16)

  -- UTF-8 bytes of a code point.
  utf8 : ℕ → List ℕ
  utf8 c =
    if c <ᵇ 128 then c ∷ []
    else if c <ᵇ 2048 then (192 + c /′ 64) ∷ (128 + c %′ 64) ∷ []
    else if c <ᵇ 65536 then (224 + c /′ 4096) ∷ (128 + (c /′ 64) %′ 64) ∷ (128 + c %′ 64) ∷ []
    else (240 + c /′ 262144) ∷ (128 + (c /′ 4096) %′ 64) ∷ (128 + (c /′ 64) %′ 64) ∷ (128 + c %′ 64) ∷ []

  -- A character as MLIR string-literal text, and its byte count:
  -- printable ASCII other than " and \ is itself; the rest is hex.
  escChar : Char → String ∧′ ℕ
  escChar ch = case Char.toℕ ch of λ c → pick c (plain c)
    where
      plain : ℕ → Bool
      plain c = (31 <ᵇ c) ∧ (c <ᵇ 127) ∧ not (c ≡ᵇ 34) ∧ not (c ≡ᵇ 92)
      pick : ℕ → Bool → String ∧′ ℕ
      pick c true  = String.fromChar ch , 1
      pick c false = String.concat (List.map hex (utf8 c)) , List.length (utf8 c)

  escape : String → String ∧′ ℕ
  escape s = List.foldr (λ ch (t , n) → case escChar ch of λ (e , k) → e ⊕ t , k + n) ("" , 0) (String.toList s)

  find : String → List (String ∧′ String) → Maybe String
  find s []              = nothing
  find s ((t , g) ∷ ts) = if s == t then just g else find s ts

-- The global holding a literal (created on first use).
globalFor : String → G String
globalFor s (st n ss) = pick (find s ss)
  where
    pick : Maybe String → List String ∧′ String ∧′ St
    pick (just g) = [] , g , st n ss
    pick nothing  = case "str" ⊕ show (List.length ss) of λ g → [] , g , st n ((s , g) ∷ ss)

-- A pointer to a literal.
strPtr : String → G String
strPtr s =
  globalFor s >>= λ g → fresh >>= λ k →
  line ("%s" ⊕ k ⊕ " = llvm.mlir.addressof @" ⊕ g ⊕ " : !llvm.ptr") >> return ("%s" ⊕ k)

globalDecl : String ∧′ String → String
globalDecl (s , g) =
  case escape s of λ (e , n) →
  "llvm.mlir.global internal constant @" ⊕ g ⊕ "(\"" ⊕ e ⊕ "\\00\") : !llvm.array<" ⊕ show (suc n) ⊕ " x i8>"

------------------------------------------------------------------------
-- Pure steps, commands

-- A pure morphism, applied to the context's names.
pureG : Γ ⇒ X → Names Γ → G (Names X)
pureG f ρ =
  fresh >>= λ k →
  case printBlockWith ("%p" ⊕ k ⊕ "_") (cseC (emit f)) (ext (ε {P = λ _ → String}) ρ) 0 of λ (ls , xs) →
  out ls >> return xs

handleG : Vec String H → Out H → G String
handleG η (file j) = return (lookup η j)
handleG η stdout   = fresh >>= λ k → line ("%o" ⊕ k ⊕ " = func.call @rt_stdout() : () -> !llvm.ptr") >> return ("%o" ⊕ k)
handleG η stderr   = fresh >>= λ k → line ("%o" ⊕ k ⊕ " = func.call @rt_stderr() : () -> !llvm.ptr") >> return ("%o" ⊕ k)

private
  -- Print a scalar: floats directly, integers widened to i64.
  printScalar : String → Scalar → String → G ⊤
  printScalar h f32 v = line ("func.call @rt_fprint_f32(" ⊕ h ⊕ ", " ⊕ v ⊕ ") : (!llvm.ptr, f32) -> ()")
  printScalar h f64 v = line ("func.call @rt_fprint_f64(" ⊕ h ⊕ ", " ⊕ v ⊕ ") : (!llvm.ptr, f64) -> ()")
  printScalar h i64 v = line ("func.call @rt_fprint_i64(" ⊕ h ⊕ ", " ⊕ v ⊕ ") : (!llvm.ptr, i64) -> ()")
  printScalar h s   v =
    fresh >>= λ k →
    line ("%x" ⊕ k ⊕ " = " ⊕ widen s ⊕ " " ⊕ v ⊕ " : " ⊕ showScalar s ⊕ " to i64") >>
    printScalar h i64 ("%x" ⊕ k)
    where
      widen : Scalar → String
      widen i1    = "arith.extui"
      widen index = "arith.index_cast"
      widen _     = "arith.extsi"

  writeBinScalar : String → Scalar → String → G ⊤
  writeBinScalar h f32 v = line ("func.call @rt_fwrite_bin_f32(" ⊕ h ⊕ ", " ⊕ v ⊕ ") : (!llvm.ptr, f32) -> ()")
  writeBinScalar h f64 v = line ("func.call @rt_fwrite_bin_f64(" ⊕ h ⊕ ", " ⊕ v ⊕ ") : (!llvm.ptr, f64) -> ()")
  writeBinScalar h i64 v = line ("func.call @rt_fwrite_bin_i64(" ⊕ h ⊕ ", " ⊕ v ⊕ ") : (!llvm.ptr, i64) -> ()")
  writeBinScalar h s   v =
    fresh >>= λ k →
    line ("%x" ⊕ k ⊕ " = " ⊕ widen s ⊕ " " ⊕ v ⊕ " : " ⊕ showScalar s ⊕ " to i64") >>
    writeBinScalar h i64 ("%x" ⊕ k)
    where
      widen : Scalar → String
      widen i1    = "arith.extui"
      widen index = "arith.index_cast"
      widen _     = "arith.extsi"

private
  bounds : String → ℕ → List String
  bounds k n =
    ("%lb" ⊕ k ⊕ " = arith.constant 0 : index")
    ∷ ("%ub" ⊕ k ⊕ " = arith.constant " ⊕ show n ⊕ " : index")
    ∷ ("%st" ⊕ k ⊕ " = arith.constant 1 : index") ∷ []

  header : String → String
  header k = "scf.for %t" ⊕ k ⊕ " = %lb" ⊕ k ⊕ " to %ub" ⊕ k ⊕ " step %st" ⊕ k

  -- Nested loops over the given extents, outermost first; the body
  -- gets the induction variables.
  forEach : List ℕ → (List String → G ⊤) → G ⊤
  forEach ns body = go ns []
    where
      go : List ℕ → List String → G ⊤
      go []       ivs = body (List.reverse ivs)
      go (n ∷ ns) ivs =
        fresh >>= λ k → capture (go ns (("%t" ⊕ k) ∷ ivs)) >>= λ (ls , _) →
        out (bounds k n ++ (header k ⊕ " {") ∷ indent (ls ++ "scf.yield" ∷ []) ++ "}" ∷ [])

  -- The same, carrying a value of type ty (initially init); the body
  -- gets the induction variables and the carried value, and returns
  -- the next one.
  foldEach : List ℕ → String → String → (List String → String → G String) → G String
  foldEach ns ty init body = go ns [] init
    where
      go : List ℕ → List String → String → G String
      go []       ivs acc = body (List.reverse ivs) acc
      go (n ∷ ns) ivs acc =
        fresh >>= λ k → capture (go ns (("%t" ⊕ k) ∷ ivs) ("%a" ⊕ k)) >>= λ (ls , r) →
        out (bounds k n
             ++ ("%r" ⊕ k ⊕ " = " ⊕ header k ⊕ " iter_args(%a" ⊕ k ⊕ " = " ⊕ acc ⊕ ") -> (" ⊕ ty ⊕ ") {")
             ∷ indent (ls ++ ("scf.yield " ⊕ r ⊕ " : " ⊕ ty) ∷ []) ++ "}" ∷ []) >>
        return ("%r" ⊕ k)

  lastOf : List String → Maybe String
  lastOf []       = nothing
  lastOf (x ∷ []) = just x
  lastOf (_ ∷ xs) = lastOf xs

  lastDim : List ℕ → ℕ
  lastDim []       = 1
  lastDim (n ∷ []) = n
  lastDim (_ ∷ ns) = lastDim ns

  -- After a tensor element: "," or, at the end of a row, a newline.
  separator : String → List ℕ → List String → G ⊤
  separator h ns ivs = sep (lastOf ivs)
    where
      sep : Maybe String → G ⊤
      sep nothing  = strPtr "\n" >>= λ nl →
        line ("func.call @rt_fputs(" ⊕ h ⊕ ", " ⊕ nl ⊕ ") : (!llvm.ptr, !llvm.ptr) -> ()")
      sep (just i) =
        strPtr "\n" >>= λ nl → strPtr "," >>= λ cm → fresh >>= λ k →
        out ( ("%c" ⊕ k ⊕ " = arith.constant " ⊕ show (lastDim ns ∸ 1) ⊕ " : index")
            ∷ ("%q" ⊕ k ⊕ " = arith.cmpi eq, " ⊕ i ⊕ ", %c" ⊕ k ⊕ " : index")
            ∷ ("%sep" ⊕ k ⊕ " = arith.select %q" ⊕ k ⊕ ", " ⊕ nl ⊕ ", " ⊕ cm ⊕ " : !llvm.ptr")
            ∷ ("func.call @rt_fputs(" ⊕ h ⊕ ", %sep" ⊕ k ⊕ ") : (!llvm.ptr, !llvm.ptr) -> ()") ∷ [])

  -- Read one scalar: floats directly, integers as i64 then narrowed.
  readScalar : String → Scalar → G String
  readScalar h s =
    fresh >>= λ k → case "%x" ⊕ k of λ x → narrow s x
    where
      callR : String → String → String → G ⊤
      callR x fn ty = line (x ⊕ " = func.call @" ⊕ fn ⊕ "(" ⊕ h ⊕ ") : (!llvm.ptr) -> " ⊕ ty)
      narrow : Scalar → String → G String
      narrow f32   x = callR x "rt_fread_f32" "f32" >> return x
      narrow f64   x = callR x "rt_fread_f64" "f64" >> return x
      narrow i64   x = callR x "rt_fread_i64" "i64" >> return x
      narrow index x = callR x "rt_fread_i64" "i64" >>
                       line (x ⊕ "n = arith.index_cast " ⊕ x ⊕ " : i64 to index") >> return (x ⊕ "n")
      narrow t     x = callR x "rt_fread_i64" "i64" >>
                       line (x ⊕ "n = arith.trunci " ⊕ x ⊕ " : i64 to " ⊕ showScalar t) >> return (x ⊕ "n")

  readBinScalar : String → Scalar → G String
  readBinScalar h s =
    fresh >>= λ k → case "%x" ⊕ k of λ x → narrow s x
    where
      callR : String → String → String → G ⊤
      callR x fn ty = line (x ⊕ " = func.call @" ⊕ fn ⊕ "(" ⊕ h ⊕ ") : (!llvm.ptr) -> " ⊕ ty)
      narrow : Scalar → String → G String
      narrow f32   x = callR x "rt_fread_bin_f32" "f32" >> return x
      narrow f64   x = callR x "rt_fread_bin_f64" "f64" >> return x
      narrow i64   x = callR x "rt_fread_bin_i64" "i64" >> return x
      narrow index x = callR x "rt_fread_bin_i64" "i64" >>
                       line (x ⊕ "n = arith.index_cast " ⊕ x ⊕ " : i64 to index") >> return (x ⊕ "n")
      narrow t     x = callR x "rt_fread_bin_i64" "i64" >>
                       line (x ⊕ "n = arith.trunci " ⊕ x ⊕ " : i64 to " ⊕ showScalar t) >> return (x ⊕ "n")

cmdG : Vec String H → Cmd H X Y → Names X → G (Names Y)
cmdG η (puts o s) _ =
  handleG η o >>= λ h → strPtr s >>= λ p →
  line ("func.call @rt_fputs(" ⊕ h ⊕ ", " ⊕ p ⊕ ") : (!llvm.ptr, !llvm.ptr) -> ()") >> return ⟨⟩
cmdG η (print o s) (‵ v) =
  handleG η o >>= λ h → printScalar h s v >> return ⟨⟩
cmdG η (printT o S s) (‵ t) =
  handleG η o >>= λ h →
  forEach (dimsᴾ S) (λ ivs →
    fresh >>= λ k →
    line ("%e" ⊕ k ⊕ " = tensor.extract " ⊕ t ⊕ "[" ⊕ commaSep ivs ⊕ "] : " ⊕ showTy (tensor S s)) >>
    printScalar h s ("%e" ⊕ k) >> separator h (dimsᴾ S) ivs) >>
  return ⟨⟩
cmdG η (readT j S s) _ =
  case showTy (tensor S s) of λ ty →
  fresh >>= λ k →
  line ("%e" ⊕ k ⊕ " = tensor.empty() : " ⊕ ty) >>
  foldEach (dimsᴾ S) ty ("%e" ⊕ k) (λ ivs acc →
    readScalar (lookup η j) s >>= λ x → fresh >>= λ m →
    line ("%n" ⊕ m ⊕ " = tensor.insert " ⊕ x ⊕ " into " ⊕ acc ⊕ "[" ⊕ commaSep ivs ⊕ "] : " ⊕ ty) >>
    return ("%n" ⊕ m)) >>= λ r →
  return (‵ r)
cmdG η (writeBinT j S s) (‵ t) =
  forEach (dimsᴾ S) (λ ivs →
    fresh >>= λ k →
    line ("%e" ⊕ k ⊕ " = tensor.extract " ⊕ t ⊕ "[" ⊕ commaSep ivs ⊕ "] : " ⊕ showTy (tensor S s)) >>
    writeBinScalar (lookup η j) s ("%e" ⊕ k)) >>
  return ⟨⟩
cmdG η (readBinT j S s) _ =
  case showTy (tensor S s) of λ ty →
  fresh >>= λ k →
  line ("%e" ⊕ k ⊕ " = tensor.empty() : " ⊕ ty) >>
  foldEach (dimsᴾ S) ty ("%e" ⊕ k) (λ ivs acc →
    readBinScalar (lookup η j) s >>= λ x → fresh >>= λ m →
    line ("%n" ⊕ m ⊕ " = tensor.insert " ⊕ x ⊕ " into " ⊕ acc ⊕ "[" ⊕ commaSep ivs ⊕ "] : " ⊕ ty) >>
    return ("%n" ⊕ m)) >>= λ r →
  return (‵ r)

------------------------------------------------------------------------
-- Regions

private
  tys : Obj → List String
  tys A = List.map showTy (leaves A)

  -- "%r:k = " when there are results.
  results : String → Obj → String
  results r A = case List.length (leaves A) of λ { zero → "" ; k → r ⊕ ":" ⊕ show k ⊕ " = " }

  -- ` -> (T…)` when there are results.
  arrow : Obj → String
  arrow A = case tys A of λ { [] → "" ; ts → " -> (" ⊕ commaSep ts ⊕ ")" }

  yield : String → ∀ {A} → Names A → String
  yield kw {A} xs = case names xs of λ
    { [] → kw
    ; ns → kw ⊕ " " ⊕ commaSep ns ⊕ " : " ⊕ commaSep (tys A) }

  -- "x0 = y0, x1 = y1".
  binds : List String → List String → List String
  binds (x ∷ xs) (y ∷ ys) = (x ⊕ " = " ⊕ y) ∷ binds xs ys
  binds _        _        = []

  typed : List String → List String → List String
  typed (x ∷ xs) (t ∷ ts) = (x ⊕ ": " ⊕ t) ∷ typed xs ts
  typed _        _        = []

progG : Prog H Γ B → Vec String H → Names Γ → G (Names B)
progG (ret f) η ρ = pureG f ρ
progG (call c a k) η ρ =
  pureG a ρ >>= λ x → cmdG η c x >>= λ y → progG k η (ρ , y)
progG (for {X = S} n i b k) η ρ =
  pureG i ρ >>= λ init → fresh >>= λ m →
  case freshNames ("%a" ⊕ m ⊕ "_") S 0 of λ (as , _) →
  case freshNames ("%r" ⊕ m ⊕ "#") S 0 of λ (rs , _) →
  capture (progG b η ((ρ , ‵ ("%i" ⊕ m)) , as)) >>= λ (body , res) →
  out ( ("%lb" ⊕ m ⊕ " = arith.constant 0 : index")
      ∷ ("%ub" ⊕ m ⊕ " = arith.constant " ⊕ show n ⊕ " : index")
      ∷ ("%st" ⊕ m ⊕ " = arith.constant 1 : index")
      ∷ (results ("%r" ⊕ m) S ⊕ "scf.for %i" ⊕ m ⊕ " = %lb" ⊕ m ⊕ " to %ub" ⊕ m ⊕ " step %st" ⊕ m
         ⊕ iterArgs (binds (names as) (names init)) ⊕ arrow S ⊕ " {")
      ∷ indent (body ++ yield "scf.yield" res ∷ [])
      ++ "}" ∷ []) >>
  progG k η (ρ , rs)
  where
    iterArgs : List String → String
    iterArgs [] = ""
    iterArgs bs = " iter_args(" ⊕ commaSep bs ⊕ ")"
progG (if {Y = Y} c t e k) η ρ =
  pureG c ρ >>= λ { (‵ cv) → fresh >>= λ m →
  case freshNames ("%r" ⊕ m ⊕ "#") Y 0 of λ (rs , _) →
  capture (progG t η ρ) >>= λ (tl , tr) →
  capture (progG e η ρ) >>= λ (el , er) →
  out ( (results ("%r" ⊕ m) Y ⊕ "scf.if " ⊕ cv ⊕ arrow Y ⊕ " {")
      ∷ indent (tl ++ yield "scf.yield" tr ∷ [])
      ++ "} else {"
      ∷ indent (el ++ yield "scf.yield" er ∷ [])
      ++ "}" ∷ []) >>
  progG k η (ρ , rs) }
progG (while {X = S} i c b k) η ρ =
  pureG i ρ >>= λ init → fresh >>= λ m →
  case freshNames ("%w" ⊕ m ⊕ "_") S 0 of λ (ws , _) →
  case freshNames ("%u" ⊕ m ⊕ "_") S 0 of λ (us , _) →
  case freshNames ("%r" ⊕ m ⊕ "#") S 0 of λ (rs , _) →
  capture (pureG c (ρ , ws)) >>= λ { (cl , ‵ cv) →
  capture (progG b η (ρ , us)) >>= λ (bl , br) →
  out ( (results ("%r" ⊕ m) S ⊕ "scf.while (" ⊕ commaSep (binds (names ws) (names init)) ⊕ ") : ("
         ⊕ commaSep (tys S) ⊕ ") -> (" ⊕ commaSep (tys S) ⊕ ") {")
      ∷ indent (cl ++ yield ("scf.condition(" ⊕ cv ⊕ ")") ws ∷ [])
      ++ "} do {"
      ∷ ("^bb0" ⊕ blockArgs (typed (names us) (tys S)) ⊕ ":")
      ∷ indent (bl ++ yield "scf.yield" br ∷ [])
      ++ "}" ∷ []) >>
  progG k η (ρ , rs) }
  where
    blockArgs : List String → String
    blockArgs [] = ""
    blockArgs as = "(" ⊕ commaSep as ⊕ ")"
progG (share g k) η ρ = pureG g ρ >>= λ y → progG k η (ρ , y)
progG (parFor n S s b k) η ρ =
  fresh >>= λ m →
  case showTy (tensor (ι n ⊗ S) s) of λ outTy →
  case showTy (tensor S s) of λ elemTy →
  case dimsᴾ S of λ ds →
  capture (pureG b (ρ , ‵ ("%i" ⊕ m))) >>= λ { (bl , ‵ v) →
  out ( ("%e" ⊕ m ⊕ " = tensor.empty() : " ⊕ outTy)
      ∷ ("%r" ⊕ m ⊕ " = scf.forall (%i" ⊕ m ⊕ ") in (" ⊕ show n ⊕ ") shared_outs(%o" ⊕ m ⊕ " = %e" ⊕ m ⊕ ") -> (" ⊕ outTy ⊕ ") {")
      ∷ indent (bl
                ++ "scf.forall.in_parallel {"
                ∷ ("  tensor.parallel_insert_slice " ⊕ v ⊕ " into %o" ⊕ m
                   ⊕ "[" ⊕ commaSep (("%i" ⊕ m) ∷ List.map (λ _ → "0") ds) ⊕ "] ["
                   ⊕ commaSep ("1" ∷ List.map show ds) ⊕ "] ["
                   ⊕ commaSep ("1" ∷ List.map (λ _ → "1") ds) ⊕ "] : "
                   ⊕ elemTy ⊕ " into " ⊕ outTy)
                ∷ "}" ∷ [])
      ++ "}" ∷ []) >>
  progG k η (ρ , ‵ ("%r" ⊕ m)) }
progG (withFile p md b k) η ρ =
  strPtr p >>= λ pp → strPtr (modeStr md) >>= λ mp → fresh >>= λ m →
  line ("%h" ⊕ m ⊕ " = func.call @rt_open(" ⊕ pp ⊕ ", " ⊕ mp ⊕ ") : (!llvm.ptr, !llvm.ptr) -> !llvm.ptr") >>
  progG b (("%h" ⊕ m) ∷ η) ρ >>= λ y →
  line ("%c" ⊕ m ⊕ " = func.call @rt_close(%h" ⊕ m ⊕ ") : (!llvm.ptr) -> i32") >>
  progG k η (ρ , y)
  where
    modeStr : Mode → String
    modeStr write  = "w"
    modeStr append = "a"
    modeStr read   = "r"

------------------------------------------------------------------------
-- A whole program: @main returns the exit code.

runtimeDecls : List String
runtimeDecls =
  "func.func private @rt_stdout() -> !llvm.ptr"
  ∷ "func.func private @rt_stderr() -> !llvm.ptr"
  ∷ "func.func private @rt_fputs(!llvm.ptr, !llvm.ptr)"
  ∷ "func.func private @rt_fprint_i64(!llvm.ptr, i64)"
  ∷ "func.func private @rt_fprint_f32(!llvm.ptr, f32)"
  ∷ "func.func private @rt_fprint_f64(!llvm.ptr, f64)"
  ∷ "func.func private @rt_fread_i64(!llvm.ptr) -> i64"
  ∷ "func.func private @rt_fread_f32(!llvm.ptr) -> f32"
  ∷ "func.func private @rt_fread_f64(!llvm.ptr) -> f64"
  ∷ "func.func private @rt_fwrite_bin_i64(!llvm.ptr, i64)"
  ∷ "func.func private @rt_fwrite_bin_f32(!llvm.ptr, f32)"
  ∷ "func.func private @rt_fwrite_bin_f64(!llvm.ptr, f64)"
  ∷ "func.func private @rt_fread_bin_i64(!llvm.ptr) -> i64"
  ∷ "func.func private @rt_fread_bin_f32(!llvm.ptr) -> f32"
  ∷ "func.func private @rt_fread_bin_f64(!llvm.ptr) -> f64"
  ∷ "func.func private @rt_open(!llvm.ptr, !llvm.ptr) -> !llvm.ptr"
  ∷ "func.func private @rt_close(!llvm.ptr) -> i32"
  ∷ []

program : Prog 0 𝟙 (‵ scalar i32) → String
program p =
  case progG p [] ⟨⟩ (st 0 []) of λ { (ls , ‵ r , st _ ss) →
  unlines ( List.map globalDecl (List.reverse ss)
         ++ runtimeDecls
         ++ "func.func @main() -> i32 {"
         ∷ indent (ls ++ ("func.return " ⊕ r ⊕ " : i32") ∷ [])
         ++ "}" ∷ []) ⊕ "\n" }
