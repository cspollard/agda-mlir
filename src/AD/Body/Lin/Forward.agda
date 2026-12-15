{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forward mode D⃗ for scalar bodies (ADPlan.md, Stage 2): the functor
-- from the free cartesian category over Body into Σ_C L
-- (Syntax.Lin.Category) that sends each generator σ to (σ , Dᴸ σ),
-- obtained from the universal property.  On a morphism f it is
-- (f , tan f), the second component being the linear derivative.
--
-- The object map of the universal functor is the identity only
-- propositionally (`⟦⟧ₒ-id`), so the generator interpretation is cast
-- along it.
------------------------------------------------------------------------

module AD.Body.Lin.Forward where

open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂; subst₂; sym; trans)

open import Syntax.Ty
open import Signature.Real using (Body)
import Syntax.Free Body as F
open import AD.Tan using (Tan)
open import AD.Body.Lin using (ΛBSig)
open import AD.Body.Lin.Tangent using (Dᴸ; tan)
open import Syntax.Lin.Core Body ΛBSig using (idˡ; _∘ˡ_; 0ˡ; π₁ˡ; π₂ˡ; ⟨_,_⟩ˡ)
open import Syntax.Lin.Category Body ΛBSig Tan using (SLCC; Hom; _,ˡ_; _∘H_; idH)
open Hom using (prim; lin)
import Syntax.Free.Universal Body SLCC ‵_ as U

⟦⟧ₒ-id : ∀ A → U.⟦ A ⟧ₒ ≡ A
⟦⟧ₒ-id 𝟙       = refl
⟦⟧ₒ-id (‵ t)   = refl
⟦⟧ₒ-id (A × B) = cong₂ _×_ (⟦⟧ₒ-id A) (⟦⟧ₒ-id B)

Dgen : U.Gens
Dgen {A} {B} σ = subst₂ Hom (sym (⟦⟧ₒ-id A)) (sym (⟦⟧ₒ-id B)) (F.gen σ ,ˡ Dᴸ σ)

open U.Interpret Dgen public renaming (⟦_⟧ to D⃗; ⟦⟧-unique to D⃗-unique)

------------------------------------------------------------------------
-- D⃗ f is (f , tan f), up to the cast along ⟦⟧ₒ-id.  The casts commute
-- with the structure of Σ_C L (each by matching the equalities, which
-- are then variables), so the proof is the induction on f.

private
  pairH : ∀ {X Y Z} → Hom X Y → Hom X Z → Hom X (Y × Z)
  pairH h k = F.⟨ prim h , prim k ⟩ ,ˡ ⟨ lin h , lin k ⟩ˡ

  castId : ∀ {X A} (e : X ≡ A) → subst₂ Hom e e idH ≡ idH
  castId refl = refl

  castComp : ∀ {X Y Z A B C} (a : X ≡ A) (b : Y ≡ B) (c : Z ≡ C) (g : Hom Y Z) (f : Hom X Y) →
             subst₂ Hom a c (g ∘H f) ≡ subst₂ Hom b c g ∘H subst₂ Hom a b f
  castComp refl refl refl g f = refl

  castInv : ∀ {X A Y B} (p : A ≡ X) (q : B ≡ Y) (h : Hom A B) →
            subst₂ Hom p q (subst₂ Hom (sym p) (sym q) (subst₂ Hom p q h)) ≡ subst₂ Hom p q h
  castInv refl refl h = refl

  castGen : ∀ {X A Y B} (p : A ≡ X) (q : B ≡ Y) (h : Hom X Y) →
            subst₂ Hom p q (subst₂ Hom (sym p) (sym q) h) ≡ h
  castGen refl refl h = refl

  castBang : ∀ {X A} (a : X ≡ A) → subst₂ Hom a refl (F.! ,ˡ 0ˡ) ≡ (F.! ,ˡ 0ˡ)
  castBang refl = refl

  castπ₁ : ∀ {X Y A B} (a : X ≡ A) (b : Y ≡ B) →
           subst₂ Hom (cong₂ _×_ a b) a (F.π₁ ,ˡ π₁ˡ) ≡ (F.π₁ ,ˡ π₁ˡ)
  castπ₁ refl refl = refl

  castπ₂ : ∀ {X Y A B} (a : X ≡ A) (b : Y ≡ B) →
           subst₂ Hom (cong₂ _×_ a b) b (F.π₂ ,ˡ π₂ˡ) ≡ (F.π₂ ,ˡ π₂ˡ)
  castπ₂ refl refl = refl

  castPair : ∀ {X Y Z A B C} (a : X ≡ A) (b : Y ≡ B) (c : Z ≡ C) (f : Hom X Y) (g : Hom X Z) →
             subst₂ Hom a (cong₂ _×_ b c) (pairH f g) ≡ pairH (subst₂ Hom a b f) (subst₂ Hom a c g)
  castPair refl refl refl f g = refl

D⃗≡ : ∀ {A B} (f : A F.⇒ B) → subst₂ Hom (⟦⟧ₒ-id A) (⟦⟧ₒ-id B) (D⃗ f) ≡ (f ,ˡ tan f)
D⃗≡ {A} F.id        = castId (⟦⟧ₒ-id A)
D⃗≡ {A} {C} (F._∘_ {B = B} g f) =
  trans (castComp (⟦⟧ₒ-id A) (⟦⟧ₒ-id B) (⟦⟧ₒ-id C) (D⃗ g) (D⃗ f))
        (cong₂ _∘H_ (D⃗≡ g) (D⃗≡ f))
D⃗≡ {A} {B} (F.gen σ)  = castGen (⟦⟧ₒ-id A) (⟦⟧ₒ-id B) (F.gen σ ,ˡ Dᴸ σ)
D⃗≡ {A} F.!         = castBang (⟦⟧ₒ-id A)
D⃗≡ {A × B} F.π₁    = castπ₁ (⟦⟧ₒ-id A) (⟦⟧ₒ-id B)
D⃗≡ {A × B} F.π₂    = castπ₂ (⟦⟧ₒ-id A) (⟦⟧ₒ-id B)
D⃗≡ {A} {B × C} F.⟨ f , g ⟩ =
  trans (castPair (⟦⟧ₒ-id A) (⟦⟧ₒ-id B) (⟦⟧ₒ-id C) (D⃗ f) (D⃗ g))
        (cong₂ pairH (D⃗≡ f) (D⃗≡ g))
