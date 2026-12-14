{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The dagger (transpose) of the linear fibre language, defined once by
-- recursion on terms from a transpose of each linear generator, and its
-- laws:
--
--   (g ∘ˡ f)ᵀ = fᵀ ∘ˡ gᵀ                   (by definition)
--   f ≈ˡ g  →  fᵀ ≈ˡ gᵀ                    ᵀ-resp
--   (reindex h f)ᵀ ≈ˡ reindex h (fᵀ)       ᵀ-reindex
--   fᵀᵀ ≈ˡ f                               ᵀᵀ  (given the same for generators)
--
-- so (f , f′) ↦ (f , f′ᵀ) is a contravariant functor on the linear
-- parts, commuting with reindexing, which is what makes it a cartesian
-- functor Σ_C L → Σ_C L^op (Syntax.Lin.Category).  The transpose of a
-- projection is an injection and of a pairing a copairing, so ᵀ
-- preserves the biproduct.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Lin.Obj

module Syntax.Lin.Dagger (Σ : Sig) (L : LinSig) where

open LinSig L
open import Syntax.Ty using (Obj)
open import Syntax.Free Σ
open import Syntax.Lin.Core Σ L
open import Syntax.Lin.Quotient Σ L

private
  variable
    Γ Θ P : Obj
    X Y Z : LObj Base

infixr 5 _∙_
_∙_ : ∀ {f g h : Lin Γ X Y} → f ≈ˡ g → g ≈ˡ h → f ≈ˡ h
_∙_ = ≈ˡ-trans

-- The transpose of each generator, a term over its own primal context.
module Transpose (Λᵀ : ∀ {P X Y} → Λ P X Y → Lin P Y X) where

  infix 10 _ᵀ
  _ᵀ : Lin Γ X Y → Lin Γ Y X
  idˡ ᵀ         = idˡ
  (f ∘ˡ g) ᵀ    = g ᵀ ∘ˡ f ᵀ
  0ˡ ᵀ          = 0ˡ
  (f +ˡ g) ᵀ    = f ᵀ +ˡ g ᵀ
  π₁ˡ ᵀ         = ι₁ˡ
  π₂ˡ ᵀ         = ι₂ˡ
  ⟨ f , g ⟩ˡ ᵀ  = [ f ᵀ , g ᵀ ]ˡ
  [ f , g ]ˡ ᵀ  = ⟨ f ᵀ , g ᵀ ⟩ˡ
  lgen l p ᵀ    = reindex p (Λᵀ l)

  -- The transpose of an injection is the projection.
  [id,0]≈π₁ : ∀ {Γ X Y} → [ idˡ {Γ} {X} , 0ˡ ]ˡ ≈ˡ π₁ˡ {Γ} {X} {Y}
  [id,0]≈π₁ = copair-uniq proj₁ˡ proj₁ˡ

  [0,id]≈π₂ : ∀ {Γ X Y} → [ 0ˡ , idˡ {Γ} {Y} ]ˡ ≈ˡ π₂ˡ {Γ} {X} {Y}
  [0,id]≈π₂ = copair-uniq proj₂ˡ proj₂ˡ

  ᵀ-resp : {f g : Lin Γ X Y} → f ≈ˡ g → f ᵀ ≈ˡ g ᵀ
  ᵀ-resp ≈ˡ-refl            = ≈ˡ-refl
  ᵀ-resp (≈ˡ-sym e)         = ≈ˡ-sym (ᵀ-resp e)
  ᵀ-resp (≈ˡ-trans e e′)    = ᵀ-resp e ∙ ᵀ-resp e′
  ᵀ-resp (∘-resp e e′)      = ∘-resp (ᵀ-resp e′) (ᵀ-resp e)
  ᵀ-resp (+-resp e e′)      = +-resp (ᵀ-resp e) (ᵀ-resp e′)
  ᵀ-resp (⟨⟩-resp e e′)     = []-resp (ᵀ-resp e) (ᵀ-resp e′)
  ᵀ-resp ([]-resp e e′)     = ⟨⟩-resp (ᵀ-resp e) (ᵀ-resp e′)
  ᵀ-resp (lgen-resp l e)    = reindex-cong e (Λᵀ l)
  ᵀ-resp assocˡ             = ≈ˡ-sym assocˡ
  ᵀ-resp idl                = idr
  ᵀ-resp idr                = idl
  ᵀ-resp +-assoc            = +-assoc
  ᵀ-resp +-comm             = +-comm
  ᵀ-resp +-unit             = +-unit
  ᵀ-resp dist-r             = dist-l
  ᵀ-resp dist-l             = dist-r
  ᵀ-resp zero-r             = zero-l
  ᵀ-resp zero-l             = zero-r
  ᵀ-resp proj₁ˡ             = inj₁ˡ
  ᵀ-resp proj₂ˡ             = inj₂ˡ
  ᵀ-resp (pair-uniq e e′)   = copair-uniq (ᵀ-resp e) (ᵀ-resp e′)
  ᵀ-resp inj₁ˡ              = ∘-resp [id,0]≈π₁ ≈ˡ-refl ∙ proj₁ˡ
  ᵀ-resp inj₂ˡ              = ∘-resp [0,id]≈π₂ ≈ˡ-refl ∙ proj₂ˡ
  ᵀ-resp (copair-uniq e e′) =
    pair-uniq (∘-resp (≈ˡ-sym [id,0]≈π₁) ≈ˡ-refl ∙ ᵀ-resp e)
              (∘-resp (≈ˡ-sym [0,id]≈π₂) ≈ˡ-refl ∙ ᵀ-resp e′)
  ᵀ-resp (𝟘-term f)         = 𝟘-init (f ᵀ)
  ᵀ-resp (𝟘-init f)         = 𝟘-term (f ᵀ)

  -- The transpose commutes with reindexing.
  ᵀ-reindex : (h : Γ ⇒ Θ) (f : Lin Θ X Y) → (reindex h f) ᵀ ≈ˡ reindex h (f ᵀ)
  ᵀ-reindex h idˡ         = ≈ˡ-refl
  ᵀ-reindex h (f ∘ˡ g)    = ∘-resp (ᵀ-reindex h g) (ᵀ-reindex h f)
  ᵀ-reindex h 0ˡ          = ≈ˡ-refl
  ᵀ-reindex h (f +ˡ g)    = +-resp (ᵀ-reindex h f) (ᵀ-reindex h g)
  ᵀ-reindex h π₁ˡ         = ≈ˡ-refl
  ᵀ-reindex h π₂ˡ         = ≈ˡ-refl
  ᵀ-reindex h ⟨ f , g ⟩ˡ  = []-resp (ᵀ-reindex h f) (ᵀ-reindex h g)
  ᵀ-reindex h [ f , g ]ˡ  = ⟨⟩-resp (ᵀ-reindex h f) (ᵀ-reindex h g)
  ᵀ-reindex h (lgen {P = P} l p) = reindex-∘ p h (Λᵀ l)

  -- Involution, given that the transpose of each generator's transpose
  -- is the generator.
  module Involution (Λᵀᵀ : ∀ {P X Y} (l : Λ P X Y) → (Λᵀ l) ᵀ ≈ˡ lgen l id) where

    ᵀᵀ : (f : Lin Γ X Y) → f ᵀ ᵀ ≈ˡ f
    ᵀᵀ idˡ         = ≈ˡ-refl
    ᵀᵀ (f ∘ˡ g)    = ∘-resp (ᵀᵀ f) (ᵀᵀ g)
    ᵀᵀ 0ˡ          = ≈ˡ-refl
    ᵀᵀ (f +ˡ g)    = +-resp (ᵀᵀ f) (ᵀᵀ g)
    ᵀᵀ π₁ˡ         = [id,0]≈π₁
    ᵀᵀ π₂ˡ         = [0,id]≈π₂
    ᵀᵀ ⟨ f , g ⟩ˡ  = ⟨⟩-resp (ᵀᵀ f) (ᵀᵀ g)
    ᵀᵀ [ f , g ]ˡ  = []-resp (ᵀᵀ f) (ᵀᵀ g)
    ᵀᵀ (lgen l p)  =
      ᵀ-reindex p (Λᵀ l) ∙ reindex-resp p (Λᵀᵀ l) ∙ lgen-resp l identityˡ
