{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Tensors as Naperian (representable) functors: a tensor of shape ns
-- is a function out of its positions.  This is the extension of the
-- container with one shape and positions Pos ns (see PLAN.md §1.3);
-- the container-morphism view arrives with M3.
------------------------------------------------------------------------

module Semantics.Tensor where

open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_)
open import Data.Unit.Base using (⊤)
open import Level using (Level)

Pos : List ℕ → Set
Pos []       = ⊤
Pos (n ∷ ns) = Fin n × Pos ns

Tensor : ∀ {a} → List ℕ → Set a → Set a
Tensor ns A = Pos ns → A
