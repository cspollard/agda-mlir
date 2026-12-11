{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Object-language types, and the objects of the free cartesian
-- category built over them.
------------------------------------------------------------------------

module Syntax.Ty where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base using (ℕ)

-- MLIR scalar (builtin) types we support.
data Scalar : Set where
  i1 i32 i64 index f32 f64 : Scalar

-- Object-language value types.  Tensors have static shapes for now.
data Ty : Set where
  scalar : Scalar → Ty
  tensor : List ℕ → Scalar → Ty

-- Objects of the free cartesian category: finite products of Ty.
-- 𝟙 is the terminal object, _⊗_ the (cartesian) product.
infixr 7 _⊗_
data Obj : Set where
  𝟙   : Obj
  ‵_  : Ty → Obj
  _⊗_ : Obj → Obj → Obj

-- The list of base types an object flattens to (its SSA values).
leaves : Obj → List Ty
leaves 𝟙       = []
leaves (‵ t)   = t ∷ []
leaves (A ⊗ B) = leaves A ++ leaves B
