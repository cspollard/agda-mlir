{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Shapes: finite-set expressions used internally for tensors.
--
-- Pos computes, so R^(S ⊗ T) = Pos S × Pos T → R and
-- R^(S ⊕ T) = Pos S ⊎ Pos T → R hold by computation.  MLIR only ever
-- sees `List ℕ`; see Linear.Shape.Flat for the boundary.
--
-- Naming: ⊗ / ⊕ here are the module tensor product / direct sum.  The
-- cartesian product of Obj (Syntax.Ty) is ×; in Lin, × of objects
-- corresponds to ⊕ (biproduct), not ⊗.
------------------------------------------------------------------------

module Linear.Shape where

open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Product.Base using (_×_)
open import Data.Sum.Base using (_⊎_)
open import Data.Unit.Base using (⊤)

infixr 7 _⊗_
infixr 6 _⊕_

data Shape : Set where
  𝟘 𝟏 : Shape
  ι   : ℕ → Shape
  _⊗_ : Shape → Shape → Shape
  _⊕_ : Shape → Shape → Shape

Pos : Shape → Set
Pos 𝟘       = ⊥
Pos 𝟏       = ⊤
Pos (ι n)   = Fin n
Pos (S ⊗ T) = Pos S × Pos T
Pos (S ⊕ T) = Pos S ⊎ Pos T

-- Number of positions.
size : Shape → ℕ
size 𝟘       = 0
size 𝟏       = 1
size (ι n)   = n
size (S ⊗ T) = size S * size T
size (S ⊕ T) = size S + size T
