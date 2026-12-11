{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Product shapes: the ⊕-free shapes, which are the shapes of MLIR
-- tensors.  Object-language tensor types are indexed by them
-- (Syntax.Ty), and MLIR sees only `dimsᴾ S : List ℕ`.
------------------------------------------------------------------------

module Linear.Prod where

open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap; map; allFin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)

open import Linear.Shape as Sh using (Shape; Pos)

infixr 7 _⊗_

data Prod : Set where
  𝟏   : Prod
  ι   : ℕ → Prod
  _⊗_ : Prod → Prod → Prod

⌜_⌝ : Prod → Shape
⌜ 𝟏 ⌝     = Sh.𝟏
⌜ ι n ⌝   = Sh.ι n
⌜ S ⊗ T ⌝ = ⌜ S ⌝ Sh.⊗ ⌜ T ⌝

P : Prod → Set
P S = Pos ⌜ S ⌝

-- The dimensions MLIR sees (agrees with Linear.Shape.Flat.dims ⌜ S ⌝).
dimsᴾ : Prod → List ℕ
dimsᴾ 𝟏       = []
dimsᴾ (ι n)   = n ∷ []
dimsᴾ (S ⊗ T) = dimsᴾ S ++ dimsᴾ T

-- All positions, in row-major order.
positions : ∀ S → List (P S)
positions 𝟏       = tt ∷ []
positions (ι n)   = allFin n
positions (S ⊗ T) = concatMap (λ p → map (p ,_) (positions T)) (positions S)
