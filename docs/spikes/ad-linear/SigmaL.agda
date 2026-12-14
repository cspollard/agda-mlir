{-# OPTIONS --without-K --safe #-}

-- Spike 0b: Σ_C L as an agda-categories CartesianCategory, for the
-- non-dependent tangent Tan : Ty → LObj.  Objects are the objects of C;
-- the fibre over A is Tan A, so products go to ⊕.
open import Syntax.Sig using (Sig)
open import Syntax.Ty using (Ty; Obj; 𝟙; ‵_; _×_)
open import LObj

module SigmaL (Σ : Sig) (Base : Set) (Λ : Obj → LObj Base → LObj Base → Set)
              (tan : Ty → LObj Base) where

open import Level using (0ℓ)
open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Syntax.Free Σ as F
open import Lin Σ Base Λ

Tan : Obj → LObj Base
Tan 𝟙       = 𝟘
Tan (‵ t)   = tan t
Tan (A × B) = Tan A ⊕ Tan B

record Hom (A B : Obj) : Set where
  constructor _,ˡ_
  field
    prim : A F.⇒ B
    lin  : Lin A (Tan A) (Tan B)

open Hom

record _≋_ {A B} (f g : Hom A B) : Set where
  constructor _,≈_
  field
    prim≈ : prim f F.≈ prim g
    lin≈  : lin f ≈ˡ lin g

open _≋_

idH : ∀ {A} → Hom A A
idH = F.id ,ˡ idˡ

infixr 9 _∘H_
_∘H_ : ∀ {A B C} → Hom B C → Hom A B → Hom A C
(g ,ˡ g′) ∘H (f ,ˡ f′) = (g F.∘ f) ,ˡ (reindex f g′ ∘ˡ f′)

SL : Category 0ℓ 0ℓ 0ℓ
SL = record
  { Obj       = Obj
  ; _⇒_       = Hom
  ; _≈_       = _≋_
  ; id        = idH
  ; _∘_       = _∘H_
  ; assoc     = λ {_ _ _ _ f g h} → assocH {f = f} {g} {h}
  ; sym-assoc = λ {_ _ _ _ f g h} → symH (assocH {f = f} {g} {h})
  ; identityˡ = F.identityˡ ,≈ ≈ˡ-trans (∘-resp ≈ˡ-refl ≈ˡ-refl) idl
  ; identityʳ = F.identityʳ ,≈ ≈ˡ-trans (∘-resp (reindex-id _) ≈ˡ-refl) idr
  ; identity² = F.identityˡ ,≈ ≈ˡ-trans (∘-resp ≈ˡ-refl ≈ˡ-refl) idl
  ; equiv     = record { refl = F.≈-refl ,≈ ≈ˡ-refl
                       ; sym = symH ; trans = transH }
  ; ∘-resp-≈  = ∘H-resp
  }
  where
    symH : ∀ {A B} {f g : Hom A B} → f ≋ g → g ≋ f
    symH (e ,≈ e′) = F.≈-sym e ,≈ ≈ˡ-sym e′
    transH : ∀ {A B} {f g h : Hom A B} → f ≋ g → g ≋ h → f ≋ h
    transH (e ,≈ e′) (d ,≈ d′) = F.≈-trans e d ,≈ ≈ˡ-trans e′ d′
    assocH : ∀ {A B C D} {f : Hom A B} {g : Hom B C} {h : Hom C D} →
             ((h ∘H g) ∘H f) ≋ (h ∘H (g ∘H f))
    assocH {f = f ,ˡ f′} {g ,ˡ g′} {h ,ˡ h′} =
      F.assoc ,≈
      ≈ˡ-trans (∘-resp ≈ˡ-refl ≈ˡ-refl)
      (≈ˡ-trans assocˡ
        (∘-resp (≈ˡ-sym (reindex-∘ g f h′)) ≈ˡ-refl))
    ∘H-resp : ∀ {A B C} {f h : Hom B C} {g i : Hom A B} → f ≋ h → g ≋ i → (f ∘H g) ≋ (h ∘H i)
    ∘H-resp {f = f ,ˡ f′} {h ,ˡ h′} {g ,ˡ g′} {i ,ˡ i′} (e ,≈ e′) (d ,≈ d′) =
      F.∘-resp-≈ e d ,≈
      ∘-resp (≈ˡ-trans (reindex-resp g e′) (reindex-cong d h′)) d′

open import Categories.Category.Cartesian SL using (Cartesian)

private
  p₁ : ∀ {C A B} (f : Hom C A) (g : Hom C B) →
       ((F.π₁ ,ˡ π₁ˡ) ∘H ((F.⟨ prim f , prim g ⟩) ,ˡ ⟨ lin f , lin g ⟩ˡ)) ≋ f
  p₁ (f ,ˡ f′) (g ,ˡ g′) = F.project₁ ,≈ proj₁ˡ
  p₂ : ∀ {C A B} (f : Hom C A) (g : Hom C B) →
       ((F.π₂ ,ˡ π₂ˡ) ∘H ((F.⟨ prim f , prim g ⟩) ,ˡ ⟨ lin f , lin g ⟩ˡ)) ≋ g
  p₂ (f ,ˡ f′) (g ,ˡ g′) = F.project₂ ,≈ proj₂ˡ
  uq : ∀ {C A B} (h : Hom C (A × B)) (f : Hom C A) (g : Hom C B) →
       ((F.π₁ ,ˡ π₁ˡ) ∘H h) ≋ f → ((F.π₂ ,ˡ π₂ˡ) ∘H h) ≋ g →
       ((F.⟨ prim f , prim g ⟩) ,ˡ ⟨ lin f , lin g ⟩ˡ) ≋ h
  uq (h ,ˡ h′) (f ,ˡ f′) (g ,ˡ g′) (e₁ ,≈ d₁) (e₂ ,≈ d₂) = F.unique e₁ e₂ ,≈ pair-uniq d₁ d₂

SL-cartesian : Cartesian
SL-cartesian = record
  { terminal = record
    { ⊤ = 𝟙
    ; ⊤-is-terminal = record
      { ! = F.! ,ˡ 0ˡ
      ; !-unique = λ { (g ,ˡ g′) → F.!-unique g ,≈ ≈ˡ-sym (𝟘-term g′) }
      }
    }
  ; products = record
    { product = λ {A} {B} → record
      { A×B      = A × B
      ; π₁       = F.π₁ ,ˡ π₁ˡ
      ; π₂       = F.π₂ ,ˡ π₂ˡ
      ; ⟨_,_⟩    = λ { (f ,ˡ f′) (g ,ˡ g′) → F.⟨ f , g ⟩ ,ˡ ⟨ f′ , g′ ⟩ˡ }
      ; project₁ = λ {_} {f} {g} → p₁ f g
      ; project₂ = λ {_} {f} {g} → p₂ f g
      ; unique   = λ {_} {h} {f} {g} → uq h f g
      }
    }
  }

SLCC : CartesianCategory 0ℓ 0ℓ 0ℓ
SLCC = record { U = SL ; cartesian = SL-cartesian }
