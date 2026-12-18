{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Σ_C L^op: the cartesian category of primal morphisms paired with
-- transposed linear derivatives (ADPlan.md, Stage 3).  Objects are the
-- objects of the free cartesian category over Σ; a morphism A ⇒ B is a
-- primal morphism f : A ⇒ B with a linear term over A from the
-- cotangent of B to the cotangent of A (the tangent types, read as
-- cotangents).  Composition is the chain rule, backwards:
--
--   (g , g′) ∘ (f , f′) = (g ∘ f , f′ ∘ˡ reindex f g′)
--
-- The product is the product on the primal part and ⊕ on the cotangent:
-- the projections are (π₁ , ι₁ˡ), (π₂ , ι₂ˡ), the pairing is
-- (⟨ f , g ⟩ , [ f′ , g′ ]ˡ), the terminal object has cotangent 𝟘.  So
-- unlike Σ_C L (Syntax.Lin.Category) the coproduct laws of ≈ˡ are used
-- (the transpose of a projection is an injection).  The functor out of
-- the free category (Syntax.Free.Universal) into this one is reverse
-- mode D⃖.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Ty using (Ty; Obj; 𝟙; ‵_; _×_)
open import Syntax.Lin.Obj

module Syntax.Lin.CategoryOp (Σ : Sig) (L : LinSig) (tan : Ty → LObj (LinSig.Base L)) where

open LinSig L
open import Level using (0ℓ)
open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
import Syntax.Free Σ as F
open import Syntax.Lin.Core Σ L
open import Syntax.Lin.Quotient Σ L

TanO : Obj → LObj Base
TanO = TanObj tan

record Hom (A B : Obj) : Set where
  constructor _,ˡ_
  field
    prim : A F.⇒ B
    lin  : Lin A (TanO B) (TanO A)

open Hom

infix 4 _≋_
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
(g ,ˡ g′) ∘H (f ,ˡ f′) = (g F.∘ f) ,ˡ (f′ ∘ˡ reindex f g′)

≋-refl : ∀ {A B} {f : Hom A B} → f ≋ f
≋-refl = F.≈-refl ,≈ ≈ˡ-refl

≋-sym : ∀ {A B} {f g : Hom A B} → f ≋ g → g ≋ f
≋-sym (e ,≈ e′) = F.≈-sym e ,≈ ≈ˡ-sym e′

≋-trans : ∀ {A B} {f g h : Hom A B} → f ≋ g → g ≋ h → f ≋ h
≋-trans (e ,≈ e′) (d ,≈ d′) = F.≈-trans e d ,≈ ≈ˡ-trans e′ d′

∘H-resp : ∀ {A B C} {f h : Hom B C} {g i : Hom A B} → f ≋ h → g ≋ i → (f ∘H g) ≋ (h ∘H i)
∘H-resp {f = f ,ˡ f′} {h ,ˡ h′} {g ,ˡ g′} {i ,ˡ i′} (e ,≈ e′) (d ,≈ d′) =
  F.∘-resp-≈ e d ,≈
  ∘-resp d′ (≈ˡ-trans (reindex-resp g e′) (reindex-cong d h′))

private
  assocH : ∀ {A B C D} {f : Hom A B} {g : Hom B C} {h : Hom C D} →
           ((h ∘H g) ∘H f) ≋ (h ∘H (g ∘H f))
  assocH {f = f ,ˡ f′} {g ,ˡ g′} {h ,ˡ h′} =
    F.assoc ,≈
    ≈ˡ-trans (∘-resp ≈ˡ-refl (∘-resp ≈ˡ-refl (≈ˡ-sym (reindex-∘ g f h′))))
             (≈ˡ-sym assocˡ)

SL : Category 0ℓ 0ℓ 0ℓ
SL = record
  { Obj       = Obj
  ; _⇒_       = Hom
  ; _≈_       = _≋_
  ; id        = idH
  ; _∘_       = _∘H_
  ; assoc     = λ {_ _ _ _ f g h} → assocH {f = f} {g} {h}
  ; sym-assoc = λ {_ _ _ _ f g h} → ≋-sym (assocH {f = f} {g} {h})
  ; identityˡ = F.identityˡ ,≈ idr
  ; identityʳ = F.identityʳ ,≈ ≈ˡ-trans (∘-resp ≈ˡ-refl (reindex-id _)) idl
  ; identity² = F.identityˡ ,≈ idl
  ; equiv     = record { refl = ≋-refl ; sym = ≋-sym ; trans = ≋-trans }
  ; ∘-resp-≈  = ∘H-resp
  }

open import Categories.Category.Cartesian SL using (Cartesian)

private
  p₁ : ∀ {C A B} (f : Hom C A) (g : Hom C B) →
       ((F.π₁ ,ˡ ι₁ˡ) ∘H ((F.⟨ prim f , prim g ⟩) ,ˡ [ lin f , lin g ]ˡ)) ≋ f
  p₁ (f ,ˡ f′) (g ,ˡ g′) = F.project₁ ,≈ inj₁ˡ

  p₂ : ∀ {C A B} (f : Hom C A) (g : Hom C B) →
       ((F.π₂ ,ˡ ι₂ˡ) ∘H ((F.⟨ prim f , prim g ⟩) ,ˡ [ lin f , lin g ]ˡ)) ≋ g
  p₂ (f ,ˡ f′) (g ,ˡ g′) = F.project₂ ,≈ inj₂ˡ

  uq : ∀ {C A B} (h : Hom C (A × B)) (f : Hom C A) (g : Hom C B) →
       ((F.π₁ ,ˡ ι₁ˡ) ∘H h) ≋ f → ((F.π₂ ,ˡ ι₂ˡ) ∘H h) ≋ g →
       ((F.⟨ prim f , prim g ⟩) ,ˡ [ lin f , lin g ]ˡ) ≋ h
  uq (h ,ˡ h′) (f ,ˡ f′) (g ,ˡ g′) (e₁ ,≈ d₁) (e₂ ,≈ d₂) =
    F.unique e₁ e₂ ,≈ copair-uniq d₁ d₂

SL-cartesian : Cartesian
SL-cartesian = record
  { terminal = record
    { ⊤ = 𝟙
    ; ⊤-is-terminal = record
      { ! = F.! ,ˡ 0ˡ
      ; !-unique = λ { (g ,ˡ g′) → F.!-unique g ,≈ ≈ˡ-sym (𝟘-init g′) }
      }
    }
  ; products = record
    { product = λ {A} {B} → record
      { A×B      = A × B
      ; π₁       = F.π₁ ,ˡ ι₁ˡ
      ; π₂       = F.π₂ ,ˡ ι₂ˡ
      ; ⟨_,_⟩    = λ { (f ,ˡ f′) (g ,ˡ g′) → F.⟨ f , g ⟩ ,ˡ [ f′ , g′ ]ˡ }
      ; project₁ = λ {_} {f} {g} → p₁ f g
      ; project₂ = λ {_} {f} {g} → p₂ f g
      ; unique   = λ {_} {h} {f} {g} → uq h f g
      }
    }
  }

SLCC : CartesianCategory 0ℓ 0ℓ 0ℓ
SLCC = record { U = SL ; cartesian = SL-cartesian }
