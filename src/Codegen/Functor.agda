{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Code generation as a functor.
--
--   emitF : Functor (Free Σ) (Code Σ)
--
-- is the functor given by the universal property of the free
-- cartesian category (Syntax.Free.Universal), sending each generator
-- to a single op.  So, by construction:
--
--   * it is a strictly cartesian functor (⟦⟧-isCartesian);
--   * it respects ≈ (emit-resp-≈): provably equal programs generate
--     code with equal dataflow;
--   * it is the unique such functor up to ≈ (⟦⟧-unique).
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Codegen.Functor (Σ : Sig) where

open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; cong₂)

open import Syntax.Ty
open import Syntax.Free Σ as F using (_⇒_)
open import Codegen.Block Σ using (Code; genC; idC; seq; pair; π₁C; π₂C; !C)
open import Codegen.Category Σ using (CodeCC; _≈_)

open import Syntax.Free.Universal Σ CodeCC ‵_ public
  using (⟦_⟧ₒ; Gens; module Interpret)

-- The interpretation of objects is (propositionally) the identity:
-- Code has the same 𝟙 and _×_ as the free category.
⟦⟧ₒ-id : ∀ A → ⟦ A ⟧ₒ ≡ A
⟦⟧ₒ-id 𝟙       = refl
⟦⟧ₒ-id (‵ t)   = refl
⟦⟧ₒ-id (A × B) = cong₂ _×_ (⟦⟧ₒ-id A) (⟦⟧ₒ-id B)

private
  cast : ∀ {A A′ B B′} → A ≡ A′ → B ≡ B′ → Code A B → Code A′ B′
  cast refl refl f = f

  cast-≈ : ∀ {A A′ B B′} (p : A ≡ A′) (q : B ≡ B′) {f g : Code A B} →
           f ≈ g → cast p q f ≈ cast p q g
  cast-≈ refl refl e = e

  sym≡ : ∀ {A B : Obj} → A ≡ B → B ≡ A
  sym≡ refl = refl

genᶜ : Gens
genᶜ {A} {B} s = cast (sym≡ (⟦⟧ₒ-id A)) (sym≡ (⟦⟧ₒ-id B)) (genC s)

-- ⟦_⟧, ⟦⟧-resp-≈, ⟦_⟧F, ⟦⟧-isCartesian, ⟦_⟧CF, ⟦⟧-unique, …
open Interpret genᶜ public

-- Code for a program, with its objects as written.
emit : ∀ {A B} → A ⇒ B → Code A B
emit {A} {B} f = cast (⟦⟧ₒ-id A) (⟦⟧ₒ-id B) ⟦ f ⟧

emit-resp-≈ : ∀ {A B} {f g : A ⇒ B} → f F.≈ g → emit f ≈ emit g
emit-resp-≈ {A} {B} e = cast-≈ (⟦⟧ₒ-id A) (⟦⟧ₒ-id B) (⟦⟧-resp-≈ e)

------------------------------------------------------------------------
-- emit preserves the structure on the nose (not just up to ≈).

private
  cast-id : ∀ {A A′} (p : A ≡ A′) → cast p p idC ≡ idC
  cast-id refl = refl

  cast-seq : ∀ {A A′ B B′ C C′} (p : A ≡ A′) (q : B ≡ B′) (r : C ≡ C′)
             (f : Code A B) (g : Code B C) →
             cast p r (seq f g) ≡ seq (cast p q f) (cast q r g)
  cast-seq refl refl refl f g = refl

  cast-cast : ∀ {A A′ B B′} (p : A ≡ A′) (q : B ≡ B′) (f : Code A′ B′) →
              cast p q (cast (sym≡ p) (sym≡ q) f) ≡ f
  cast-cast refl refl f = refl

  cast-! : ∀ {A A′} (p : A ≡ A′) → cast p refl !C ≡ !C
  cast-! refl = refl

  cast-π₁ : ∀ {A A′ B B′} (p : A ≡ A′) (q : B ≡ B′) → cast (cong₂ _×_ p q) p π₁C ≡ π₁C
  cast-π₁ refl refl = refl

  cast-π₂ : ∀ {A A′ B B′} (p : A ≡ A′) (q : B ≡ B′) → cast (cong₂ _×_ p q) q π₂C ≡ π₂C
  cast-π₂ refl refl = refl

  cast-pair : ∀ {A A′ B B′ C C′} (p : C ≡ C′) (q : A ≡ A′) (r : B ≡ B′)
              (f : Code C A) (g : Code C B) →
              cast p (cong₂ _×_ q r) (pair f g) ≡ pair (cast p q f) (cast p r g)
  cast-pair refl refl refl f g = refl

emit-id : ∀ {A} → emit (F.id {A}) ≡ idC
emit-id {A} = cast-id (⟦⟧ₒ-id A)

emit-∘ : ∀ {A B C} (f : B ⇒ C) (g : A ⇒ B) → emit (f F.∘ g) ≡ seq (emit g) (emit f)
emit-∘ {A} {B} {C} f g = cast-seq (⟦⟧ₒ-id A) (⟦⟧ₒ-id B) (⟦⟧ₒ-id C) ⟦ g ⟧ ⟦ f ⟧

emit-gen : ∀ {A B} (s : Σ A B) → emit (F.gen s) ≡ genC s
emit-gen {A} {B} s = cast-cast (⟦⟧ₒ-id A) (⟦⟧ₒ-id B) (genC s)

emit-! : ∀ {A} → emit (F.! {A}) ≡ !C
emit-! {A} = cast-! (⟦⟧ₒ-id A)

emit-π₁ : ∀ {A B} → emit (F.π₁ {A} {B}) ≡ π₁C
emit-π₁ {A} {B} = cast-π₁ (⟦⟧ₒ-id A) (⟦⟧ₒ-id B)

emit-π₂ : ∀ {A B} → emit (F.π₂ {A} {B}) ≡ π₂C
emit-π₂ {A} {B} = cast-π₂ (⟦⟧ₒ-id A) (⟦⟧ₒ-id B)

emit-⟨⟩ : ∀ {A B C} (f : C ⇒ A) (g : C ⇒ B) → emit F.⟨ f , g ⟩ ≡ pair (emit f) (emit g)
emit-⟨⟩ {A} {B} {C} f g = cast-pair (⟦⟧ₒ-id C) (⟦⟧ₒ-id A) (⟦⟧ₒ-id B) ⟦ f ⟧ ⟦ g ⟧
