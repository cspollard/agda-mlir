{-# OPTIONS --without-K --safe #-}

-- Spike 0b: the linear fibre language over a primal signature Σ, with
-- linear generators Λ (indexed by the primal object they read).
open import Syntax.Sig using (Sig)
open import Syntax.Ty using (Obj)
open import LObj

module Lin (Σ : Sig) (Base : Set) (Λ : Obj → LObj Base → LObj Base → Set) where

open import Syntax.Free Σ

private
  variable
    Γ Θ P : Obj
    X Y Z W : LObj Base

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

-- Reindexing along a primal morphism.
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

-- ι₁, ι₂ are derived.
ι₁ˡ : Lin Γ X (X ⊕ Y)
ι₁ˡ = ⟨ idˡ , 0ˡ ⟩ˡ

ι₂ˡ : Lin Γ Y (X ⊕ Y)
ι₂ˡ = ⟨ 0ˡ , idˡ ⟩ˡ

private
  variable
    f f′ g g′ h : Lin Γ X Y
    p q : Γ ⇒ P

infix 4 _≈ˡ_
data _≈ˡ_ : Lin Γ X Y → Lin Γ X Y → Set where
  ≈ˡ-refl   : f ≈ˡ f
  ≈ˡ-sym    : f ≈ˡ g → g ≈ˡ f
  ≈ˡ-trans  : f ≈ˡ g → g ≈ˡ h → f ≈ˡ h
  ∘-resp    : f ≈ˡ f′ → g ≈ˡ g′ → f ∘ˡ g ≈ˡ f′ ∘ˡ g′
  +-resp    : f ≈ˡ f′ → g ≈ˡ g′ → f +ˡ g ≈ˡ f′ +ˡ g′
  ⟨⟩-resp   : f ≈ˡ f′ → g ≈ˡ g′ → ⟨ f , g ⟩ˡ ≈ˡ ⟨ f′ , g′ ⟩ˡ
  []-resp   : f ≈ˡ f′ → g ≈ˡ g′ → [ f , g ]ˡ ≈ˡ [ f′ , g′ ]ˡ
  lgen-resp : ∀ (l : Λ P X Y) → p ≈ q → lgen l p ≈ˡ lgen l q
  -- category
  assocˡ    : {f : Lin Γ X Y} {g : Lin Γ Y Z} {h : Lin Γ Z W} → (h ∘ˡ g) ∘ˡ f ≈ˡ h ∘ˡ (g ∘ˡ f)
  idl       : idˡ ∘ˡ f ≈ˡ f
  idr       : f ∘ˡ idˡ ≈ˡ f
  -- commutative monoid, bilinear composition
  +-assoc   : (f +ˡ g) +ˡ h ≈ˡ f +ˡ (g +ˡ h)
  +-comm    : f +ˡ g ≈ˡ g +ˡ f
  +-unit    : 0ˡ +ˡ f ≈ˡ f
  dist-r    : (f +ˡ g) ∘ˡ h ≈ˡ f ∘ˡ h +ˡ g ∘ˡ h
  dist-l    : h ∘ˡ (f +ˡ g) ≈ˡ h ∘ˡ f +ˡ h ∘ˡ g
  zero-r    : {f : Lin Γ X Y} → (0ˡ {X = Y} {Y = Z}) ∘ˡ f ≈ˡ 0ˡ
  zero-l    : {f : Lin Γ Y Z} → f ∘ˡ (0ˡ {X = X} {Y = Y}) ≈ˡ 0ˡ
  -- product
  proj₁ˡ    : π₁ˡ ∘ˡ ⟨ f , g ⟩ˡ ≈ˡ f
  proj₂ˡ    : π₂ˡ ∘ˡ ⟨ f , g ⟩ˡ ≈ˡ g
  pair-uniq : π₁ˡ ∘ˡ h ≈ˡ f → π₂ˡ ∘ˡ h ≈ˡ g → ⟨ f , g ⟩ˡ ≈ˡ h
  -- coproduct
  inj₁ˡ     : [ f , g ]ˡ ∘ˡ ι₁ˡ ≈ˡ f
  inj₂ˡ     : [ f , g ]ˡ ∘ˡ ι₂ˡ ≈ˡ g
  copair-uniq : h ∘ˡ ι₁ˡ ≈ˡ f → h ∘ˡ ι₂ˡ ≈ˡ g → [ f , g ]ˡ ≈ˡ h
  -- the zero object
  𝟘-term    : (f : Lin Γ X 𝟘) → f ≈ˡ 0ˡ
  𝟘-init    : (f : Lin Γ 𝟘 Y) → f ≈ˡ 0ˡ

-- Reindexing respects ≈ˡ.
reindex-resp : (k : Γ ⇒ Θ) → {f g : Lin Θ X Y} → f ≈ˡ g → reindex k f ≈ˡ reindex k g
reindex-resp k ≈ˡ-refl          = ≈ˡ-refl
reindex-resp k (≈ˡ-sym e)       = ≈ˡ-sym (reindex-resp k e)
reindex-resp k (≈ˡ-trans e e′)  = ≈ˡ-trans (reindex-resp k e) (reindex-resp k e′)
reindex-resp k (∘-resp e e′)    = ∘-resp (reindex-resp k e) (reindex-resp k e′)
reindex-resp k (+-resp e e′)    = +-resp (reindex-resp k e) (reindex-resp k e′)
reindex-resp k (⟨⟩-resp e e′)   = ⟨⟩-resp (reindex-resp k e) (reindex-resp k e′)
reindex-resp k ([]-resp e e′)   = []-resp (reindex-resp k e) (reindex-resp k e′)
reindex-resp k (lgen-resp l e)  = lgen-resp l (∘-resp-≈ e ≈-refl)
reindex-resp k assocˡ           = assocˡ
reindex-resp k idl              = idl
reindex-resp k idr              = idr
reindex-resp k +-assoc          = +-assoc
reindex-resp k +-comm           = +-comm
reindex-resp k +-unit           = +-unit
reindex-resp k dist-r           = dist-r
reindex-resp k dist-l           = dist-l
reindex-resp k zero-r           = zero-r
reindex-resp k zero-l           = zero-l
reindex-resp k proj₁ˡ           = proj₁ˡ
reindex-resp k proj₂ˡ           = proj₂ˡ
reindex-resp k (pair-uniq e e′) = pair-uniq (reindex-resp k e) (reindex-resp k e′)
reindex-resp k inj₁ˡ            = inj₁ˡ
reindex-resp k inj₂ˡ            = inj₂ˡ
reindex-resp k (copair-uniq e e′) = copair-uniq (reindex-resp k e) (reindex-resp k e′)
reindex-resp k (𝟘-term f)       = 𝟘-term (reindex k f)
reindex-resp k (𝟘-init f)       = 𝟘-init (reindex k f)

-- Reindexing respects ≈ of the primal morphism.
reindex-cong : {h k : Γ ⇒ Θ} → h ≈ k → (f : Lin Θ X Y) → reindex h f ≈ˡ reindex k f
reindex-cong e idˡ         = ≈ˡ-refl
reindex-cong e (f ∘ˡ g)    = ∘-resp (reindex-cong e f) (reindex-cong e g)
reindex-cong e 0ˡ          = ≈ˡ-refl
reindex-cong e (f +ˡ g)    = +-resp (reindex-cong e f) (reindex-cong e g)
reindex-cong e π₁ˡ         = ≈ˡ-refl
reindex-cong e π₂ˡ         = ≈ˡ-refl
reindex-cong e ⟨ f , g ⟩ˡ  = ⟨⟩-resp (reindex-cong e f) (reindex-cong e g)
reindex-cong e [ f , g ]ˡ  = []-resp (reindex-cong e f) (reindex-cong e g)
reindex-cong e (lgen l p)  = lgen-resp l (∘-resp-≈ ≈-refl e)

-- Functoriality of reindexing.
reindex-id : (f : Lin Γ X Y) → reindex id f ≈ˡ f
reindex-id idˡ         = ≈ˡ-refl
reindex-id (f ∘ˡ g)    = ∘-resp (reindex-id f) (reindex-id g)
reindex-id 0ˡ          = ≈ˡ-refl
reindex-id (f +ˡ g)    = +-resp (reindex-id f) (reindex-id g)
reindex-id π₁ˡ         = ≈ˡ-refl
reindex-id π₂ˡ         = ≈ˡ-refl
reindex-id ⟨ f , g ⟩ˡ  = ⟨⟩-resp (reindex-id f) (reindex-id g)
reindex-id [ f , g ]ˡ  = []-resp (reindex-id f) (reindex-id g)
reindex-id (lgen l p)  = lgen-resp l identityʳ

reindex-∘ : ∀ {A B C} (g : B ⇒ C) (k : A ⇒ B) (f : Lin C X Y) →
            reindex (g ∘ k) f ≈ˡ reindex k (reindex g f)
reindex-∘ g k idˡ         = ≈ˡ-refl
reindex-∘ g k (f ∘ˡ h)    = ∘-resp (reindex-∘ g k f) (reindex-∘ g k h)
reindex-∘ g k 0ˡ          = ≈ˡ-refl
reindex-∘ g k (f +ˡ h)    = +-resp (reindex-∘ g k f) (reindex-∘ g k h)
reindex-∘ g k π₁ˡ         = ≈ˡ-refl
reindex-∘ g k π₂ˡ         = ≈ˡ-refl
reindex-∘ g k ⟨ f , h ⟩ˡ  = ⟨⟩-resp (reindex-∘ g k f) (reindex-∘ g k h)
reindex-∘ g k [ f , h ]ˡ  = []-resp (reindex-∘ g k f) (reindex-∘ g k h)
reindex-∘ g k (lgen l p)  = lgen-resp l (≈-sym assoc)
