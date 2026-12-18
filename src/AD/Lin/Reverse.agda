{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Reverse mode D⃖ (ADPlan.md, Stage 3): the functor from the free
-- cartesian category over Σ into Σ_C L^op (Syntax.Lin.CategoryOp) that
-- sends each generator σ to (σ , (Dᴸ σ)ᵀ), obtained from the universal
-- property: no reverse rule is written.  Generic in Σ, the linear
-- generators Λ with their transposes Λᵀ, and the linear derivatives Dᴸ
-- (the same Dᴸ as forward mode, AD.Lin.Forward); instances AD.Body.Lin
-- and AD.Linalg.Lin.
--
-- Theorem (D⃖≡): D⃖ f is (f , (tan f)ᵀ), up to ≈ˡ, for every f: forward
-- and reverse mode have transposed linear parts.  Both functors agree on
-- the generators, so this is the induction on f (the universal property
-- makes each case a definition, and the transpose commutes with
-- reindexing and composition: Syntax.Lin.Dagger).  As in AD.Lin.Forward,
-- the object map of the universal functor is the identity only
-- propositionally (`⟦⟧ₒ-id`), so the generators are cast along it.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Ty
open import Syntax.Lin.Obj using (LObj)

module AD.Lin.Reverse {Σ : Sig} (Λ : Obj → LObj Ty → LObj Ty → Set) where

open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂; subst₂; sym; trans)

import Syntax.Free Σ as F
open import AD.Tan using (Tan; TanO)
import AD.Lin.Tangent {Σ} Λ as T
open import Syntax.Lin.Core Σ (T.LS) using (Lin; idˡ; _∘ˡ_; 0ˡ; π₁ˡ; π₂ˡ; ⟨_,_⟩ˡ; [_,_]ˡ; ι₁ˡ; ι₂ˡ; reindex)
open import Syntax.Lin.Quotient Σ (T.LS) using (_≈ˡ_; ≈ˡ-refl; ≈ˡ-trans; ≈ˡ-sym; ∘-resp; []-resp)
import Syntax.Lin.Dagger Σ (T.LS) as Dag
open import Syntax.Lin.CategoryOp Σ T.LS Tan using (SLCC; Hom; _,ˡ_; _∘H_; idH; _≋_; _,≈_; ≋-refl; ≋-trans; ∘H-resp)
open Hom using (prim; lin)
import Syntax.Free.Universal Σ SLCC ‵_ as U

⟦⟧ₒ-id : ∀ A → U.⟦ A ⟧ₒ ≡ A
⟦⟧ₒ-id 𝟙       = refl
⟦⟧ₒ-id (‵ t)   = refl
⟦⟧ₒ-id (A × B) = cong₂ _×_ (⟦⟧ₒ-id A) (⟦⟧ₒ-id B)

private
  pairH : ∀ {X Y Z} → Hom X Y → Hom X Z → Hom X (Y × Z)
  pairH h k = F.⟨ prim h , prim k ⟩ ,ˡ [ lin h , lin k ]ˡ

  ≡→≋ : ∀ {A B} {f g : Hom A B} → f ≡ g → f ≋ g
  ≡→≋ refl = ≋-refl

  castId : ∀ {X A} (e : X ≡ A) → subst₂ Hom e e idH ≡ idH
  castId refl = refl

  castComp : ∀ {X Y Z A B C} (a : X ≡ A) (b : Y ≡ B) (c : Z ≡ C) (g : Hom Y Z) (f : Hom X Y) →
             subst₂ Hom a c (g ∘H f) ≡ subst₂ Hom b c g ∘H subst₂ Hom a b f
  castComp refl refl refl g f = refl

  castGen : ∀ {X A Y B} (p : A ≡ X) (q : B ≡ Y) (h : Hom X Y) →
            subst₂ Hom p q (subst₂ Hom (sym p) (sym q) h) ≡ h
  castGen refl refl h = refl

  castBang : ∀ {X A} (a : X ≡ A) → subst₂ Hom a refl (F.! ,ˡ 0ˡ) ≡ (F.! ,ˡ 0ˡ)
  castBang refl = refl

  castπ₁ : ∀ {X Y A B} (a : X ≡ A) (b : Y ≡ B) →
           subst₂ Hom (cong₂ _×_ a b) a (F.π₁ ,ˡ ι₁ˡ) ≡ (F.π₁ ,ˡ ι₁ˡ)
  castπ₁ refl refl = refl

  castπ₂ : ∀ {X Y A B} (a : X ≡ A) (b : Y ≡ B) →
           subst₂ Hom (cong₂ _×_ a b) b (F.π₂ ,ˡ ι₂ˡ) ≡ (F.π₂ ,ˡ ι₂ˡ)
  castπ₂ refl refl = refl

  castPair : ∀ {X Y Z A B C} (a : X ≡ A) (b : Y ≡ B) (c : Z ≡ C) (f : Hom X Y) (g : Hom X Z) →
             subst₂ Hom a (cong₂ _×_ b c) (pairH f g) ≡ pairH (subst₂ Hom a b f) (subst₂ Hom a c g)
  castPair refl refl refl f g = refl

  pairH-resp : ∀ {X Y Z} {f f′ : Hom X Y} {g g′ : Hom X Z} → f ≋ f′ → g ≋ g′ → pairH f g ≋ pairH f′ g′
  pairH-resp (e ,≈ e′) (d ,≈ d′) =
    F.unique (F.≈-trans F.project₁ (F.≈-sym e)) (F.≈-trans F.project₂ (F.≈-sym d)) ,≈ []-resp e′ d′

module With (Λᵀ : ∀ {P X Y} → Λ P X Y → Lin P Y X)
            (Dᴸ : ∀ {A B} → Σ A B → Lin A (TanO A) (TanO B)) where

  open T.Extend Dᴸ using (tan)
  open Dag.Transpose Λᵀ using (_ᵀ; ᵀ-reindex)

  Dgen : U.Gens
  Dgen {A} {B} σ = subst₂ Hom (sym (⟦⟧ₒ-id A)) (sym (⟦⟧ₒ-id B)) (F.gen σ ,ˡ ((Dᴸ σ) ᵀ))

  open U.Interpret Dgen public renaming (⟦_⟧ to D⃖; ⟦⟧-unique to D⃖-unique)

  D⃖≡ : ∀ {A B} (f : A F.⇒ B) → subst₂ Hom (⟦⟧ₒ-id A) (⟦⟧ₒ-id B) (D⃖ f) ≋ (f ,ˡ ((tan f) ᵀ))
  D⃖≡ {A} F.id        = ≡→≋ (castId (⟦⟧ₒ-id A))
  D⃖≡ {A} {C} (F._∘_ {B = B} g f) =
    ≋-trans (≡→≋ (castComp (⟦⟧ₒ-id A) (⟦⟧ₒ-id B) (⟦⟧ₒ-id C) (D⃖ g) (D⃖ f)))
   (≋-trans (∘H-resp (D⃖≡ g) (D⃖≡ f))
            (F.≈-refl ,≈ ∘-resp ≈ˡ-refl (≈ˡ-sym (ᵀ-reindex f (tan g)))))
  D⃖≡ {A} {B} (F.gen σ)  = ≡→≋ (castGen (⟦⟧ₒ-id A) (⟦⟧ₒ-id B) (F.gen σ ,ˡ ((Dᴸ σ) ᵀ)))
  D⃖≡ {A} F.!         = ≡→≋ (castBang (⟦⟧ₒ-id A))
  D⃖≡ {A × B} F.π₁    = ≡→≋ (castπ₁ (⟦⟧ₒ-id A) (⟦⟧ₒ-id B))
  D⃖≡ {A × B} F.π₂    = ≡→≋ (castπ₂ (⟦⟧ₒ-id A) (⟦⟧ₒ-id B))
  D⃖≡ {A} {B × C} F.⟨ f , g ⟩ =
    ≋-trans (≡→≋ (castPair (⟦⟧ₒ-id A) (⟦⟧ₒ-id B) (⟦⟧ₒ-id C) (D⃖ f) (D⃖ g)))
            (pairH-resp (D⃖≡ f) (D⃖≡ g))
