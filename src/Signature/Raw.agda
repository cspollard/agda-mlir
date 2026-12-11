{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Raw (unchecked) MLIR as a generator.
--
-- The boundary is typed (A ⇒ B); the body is an unchecked string in
-- which the placeholders {i0}, {i1}, … stand for the flattened inputs
-- and {o0}, {o1}, … for fresh SSA names bound to the outputs.
--
-- Raw ops have no reference semantics.  By the universal property this
-- is explicit: a program over a signature containing Raw can be
-- emitted, but its reference semantics (and anything proven through
-- it) exists only once each raw op used is given a meaning.
------------------------------------------------------------------------

module Signature.Raw where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Char.Base as Char using (Char)
open import Agda.Builtin.Char using (primCharEquality)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _+_; _∸_)
open import Data.Product.Base using (_×_; _,_)
open import Data.String.Base as String using (String)

open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Codegen.Emit using (EmitGen; flatten; freshVal; line; return; _>>=_)

record Raw (A B : Obj) : Set where
  constructor raw
  field mlir : String

------------------------------------------------------------------------
-- Placeholder substitution

private
  nth : ℕ → List String → Maybe String
  nth _       []       = nothing
  nth zero    (x ∷ _)  = just x
  nth (suc n) (_ ∷ xs) = nth n xs

  infix 4 _==ᶜ_
  _==ᶜ_ = primCharEquality

  digit? : Char → Maybe ℕ
  digit? c = if Char.isDigit c then just (Char.toℕ c ∸ 48) else nothing

  -- Read digits terminated by '}'; return the number and the rest.
  number : ℕ → List Char → Maybe (ℕ × List Char)
  number acc []       = nothing
  number acc (c ∷ cs) with c ==ᶜ '}' | digit? c
  ... | true  | _       = just (acc , cs)
  ... | false | just d  = number (acc * 10 + d) cs
  ... | false | nothing = nothing

  -- Fuel = length of input, so this is structurally terminating.
  subst : ℕ → List String → List String → List Char → List Char
  subst zero    _   _    cs = cs
  subst (suc _) _   _    [] = []
  subst (suc k) ins outs ('{' ∷ t ∷ cs) with t ==ᶜ 'i' | t ==ᶜ 'o' | number 0 cs
  ... | true  | _     | just (n , rest) = splice (nth n ins)  rest
    where splice : Maybe String → List Char → List Char
          splice (just s) r = String.toList s List.++ subst k ins outs r
          splice nothing  r = '{' ∷ t ∷ subst k ins outs cs
  ... | false | true  | just (n , rest) = splice (nth n outs) rest
    where splice : Maybe String → List Char → List Char
          splice (just s) r = String.toList s List.++ subst k ins outs r
          splice nothing  r = '{' ∷ t ∷ subst k ins outs cs
  ... | _     | _     | _               = '{' ∷ subst k ins outs (t ∷ cs)
  subst (suc k) ins outs (c ∷ cs) = c ∷ subst k ins outs cs

instantiate : List String → List String → String → String
instantiate ins outs s =
  let cs = String.toList s in String.fromList (subst (List.length cs) ins outs cs)

emitRaw : EmitGen Raw
emitRaw {A} {B} (raw s) v =
  freshVal B >>= λ out →
  line (instantiate (flatten A v) (flatten B out) s) >>= λ _ →
  return out
