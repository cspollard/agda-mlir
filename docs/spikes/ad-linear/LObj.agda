{-# OPTIONS --without-K --safe #-}

-- Spike 0b: objects of the linear fibre.
module LObj where

infixr 7 _⊕_
data LObj (Base : Set) : Set where
  𝟘   : LObj Base
  ⌈_⌉ : Base → LObj Base
  _⊕_ : LObj Base → LObj Base → LObj Base
