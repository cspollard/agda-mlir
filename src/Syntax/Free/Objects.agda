{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Interpretation of objects in a cartesian category.
--
-- Kept separate from Syntax.Free.Universal (and independent of any
-- signature), so that interpretations of different signatures into
-- the same category agree on objects definitionally.
------------------------------------------------------------------------

open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Syntax.Ty using (Ty; Obj; 𝟙; ‵_; _⊗_)

module Syntax.Free.Objects
  {o ℓ e} (𝒟 : CartesianCategory o ℓ e) (⟦_⟧ᵀ : Ty → CartesianCategory.Obj 𝒟)
  where

private module 𝒟 = CartesianCategory 𝒟
open import Categories.Object.Terminal 𝒟.U using (Terminal)
open import Categories.Category.BinaryProducts 𝒟.U using (BinaryProducts)
private
  module T = Terminal 𝒟.terminal
  module P = BinaryProducts 𝒟.products

⟦_⟧ₒ : Obj → 𝒟.Obj
⟦ 𝟙 ⟧ₒ     = T.⊤
⟦ ‵ t ⟧ₒ   = ⟦ t ⟧ᵀ
⟦ A ⊗ B ⟧ₒ = ⟦ A ⟧ₒ P.× ⟦ B ⟧ₒ
