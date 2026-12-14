{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The syntax of the linear fibre language over a primal signature Σ and
-- a linear signature L: the judgement Γ ⊢ X ⊸ Y, for a primal context
-- Γ (an object of the free cartesian category over Σ) and linear
-- objects X, Y.
--
-- Terms: the category structure, the commutative-monoid structure on
-- homs (0, +), the finite biproduct (π, ⟨_,_⟩ for the product and
-- [_,_] for the coproduct; the injections are derived), and the linear
-- generators of L applied to a primal morphism.  The equality is in
-- Syntax.Lin.Quotient.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Lin.Obj

module Syntax.Lin.Core (Σ : Sig) (L : LinSig) where

open LinSig L
open import Syntax.Ty using (Obj)
open import Syntax.Free Σ

private
  variable
    Γ Θ P : Obj
    X Y Z : LObj Base

infixr 9 _∘ˡ_
infixl 6 _+ˡ_

data Lin : Obj → LObj Base → LObj Base → Set where
  idˡ    : Lin Γ X X
  _∘ˡ_   : Lin Γ Y Z → Lin Γ X Y → Lin Γ X Z
  0ˡ     : Lin Γ X Y
  _+ˡ_   : Lin Γ X Y → Lin Γ X Y → Lin Γ X Y
  π₁ˡ    : Lin Γ (X ⊕ Y) X
  π₂ˡ    : Lin Γ (X ⊕ Y) Y
  ⟨_,_⟩ˡ : Lin Γ X Y → Lin Γ X Z → Lin Γ X (Y ⊕ Z)
  [_,_]ˡ : Lin Γ X Z → Lin Γ Y Z → Lin Γ (X ⊕ Y) Z
  lgen   : Λ P X Y → Γ ⇒ P → Lin Γ X Y

-- Reindexing along a primal morphism: precompose every primal argument.
reindex : Γ ⇒ Θ → Lin Θ X Y → Lin Γ X Y
reindex h idˡ         = idˡ
reindex h (f ∘ˡ g)    = reindex h f ∘ˡ reindex h g
reindex h 0ˡ          = 0ˡ
reindex h (f +ˡ g)    = reindex h f +ˡ reindex h g
reindex h π₁ˡ         = π₁ˡ
reindex h π₂ˡ         = π₂ˡ
reindex h ⟨ f , g ⟩ˡ  = ⟨ reindex h f , reindex h g ⟩ˡ
reindex h [ f , g ]ˡ  = [ reindex h f , reindex h g ]ˡ
reindex h (lgen l p)  = lgen l (p ∘ h)

-- The injections are derived from pairing, so that the transpose of a
-- projection is a term and `ev` of a pair is a pair (no `a + 0`).
ι₁ˡ : Lin Γ X (X ⊕ Y)
ι₁ˡ = ⟨ idˡ , 0ˡ ⟩ˡ

ι₂ˡ : Lin Γ Y (X ⊕ Y)
ι₂ˡ = ⟨ 0ˡ , idˡ ⟩ˡ
