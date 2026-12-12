{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The full signature of tensor programs: scalar bodies, comparisons
-- and casts, linalg generics and the index tensor,
--
--   Σ = (Body ⊕ Cmp) ⊕ (Linalg ⊕ Iota),
--
-- with its MLIR printer and generator equality (for CSE).
------------------------------------------------------------------------

module Signature.Full where

open import Syntax.Sig using (Sig; _⊕_)
open import Syntax.DecEq using (Dec₂)
open import Codegen.Emit using (PrintGen; _⊕ᴱ_)
open import Signature.Real using (Body; printBody)
open import Signature.Cmp using (Cmp; printCmp)
open import Signature.Linalg using (Linalg; printLinalg)
open import Signature.Iota using (Iota; printIota; eqIota)
open import Signature.DecEq using (eq⊕; eqBody; eqCmp)
open import Signature.Linalg.DecEq using (eqLinalg)

Σ : Sig
Σ = (Body ⊕ Cmp) ⊕ (Linalg ⊕ Iota)

printΣ : PrintGen Σ
printΣ = (printBody ⊕ᴱ printCmp) ⊕ᴱ (printLinalg ⊕ᴱ printIota)

eqΣ : Dec₂ Σ
eqΣ = eq⊕ (eq⊕ eqBody eqCmp) (eq⊕ eqLinalg eqIota)
