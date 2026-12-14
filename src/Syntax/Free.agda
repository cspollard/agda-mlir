{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The free cartesian category over a signature Σ.
--
-- Morphisms are syntax (Syntax.Free.Core); _≈_ is the least congruence
-- making the syntax a cartesian category (Syntax.Free.Quotient with
-- the empty theory).  A signature with equations uses Quotient with
-- its own theory; the morphisms are the same.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Syntax.Free (Σ : Sig) where

open import Data.Empty using (⊥)
open import Syntax.Free.Core Σ public

-- The theory with no equations.
noAxioms : Theory
noAxioms _ _ = ⊥

open import Syntax.Free.Quotient Σ noAxioms public
