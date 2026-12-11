{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Signatures: typed generators (primitive operations) of the DSL.
-- Signatures are open: dialect modules contribute their own, and
-- programs use the sum of the signatures they need.
------------------------------------------------------------------------

module Syntax.Sig where

open import Data.Empty using (⊥)
open import Data.Sum.Base using (_⊎_)
open import Syntax.Ty using (Obj)

Sig : Set₁
Sig = Obj → Obj → Set

-- The empty signature: the free category over it has only structure.
∅ : Sig
∅ _ _ = ⊥

-- Sum of signatures.
infixr 4 _⊕_
_⊕_ : Sig → Sig → Sig
(Σ₁ ⊕ Σ₂) A B = Σ₁ A B ⊎ Σ₂ A B
