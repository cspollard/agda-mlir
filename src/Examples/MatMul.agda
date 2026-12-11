{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Matmul as a span: its affine maps, and a concrete product over ℕ.
------------------------------------------------------------------------

module Examples.MatMul where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.Properties using (+-*-semiring)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Linear.Index
open import Linear.Einsum +-*-semiring

open MatMul (ι 2) (ι 3) (ι 4)

_ : affineMap legN ≡ "affine_map<(d0, d1, d2) -> (d0, d1)>"
_ = refl

_ : affineMap legM ≡ "affine_map<(d0, d1, d2) -> (d1, d2)>"
_ = refl

_ : affineMap out ≡ "affine_map<(d0, d1, d2) -> (d0, d2)>"
_ = refl

-- N i k = i + k,  M k j = k * j;  (N M) 1 3 = Σₖ (1 + k)(3k) = 0 + 6 + 18 = 24
private
  N : Vec (ι 2 ⊗ ι 3)
  N (i , k) = toℕ i + toℕ k

  M : Vec (ι 3 ⊗ ι 4)
  M (k , j) = toℕ k * toℕ j

_ : matmul N M (suc zero , suc (suc (suc zero))) ≡ 24
_ = refl
