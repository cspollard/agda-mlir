{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The code-generation category.
--
--   objects    Obj
--   morphisms  SSA blocks (Codegen.Block), de Bruijn named
--   equality   same dataflow on the generic input (Codegen.Unfold):
--              α-equivalence, dead code, op order and sharing are
--              all invisible.
--
-- It is cartesian, with the same objects for 𝟙 and _⊗_ as the free
-- category, so the universal property gives a strictly cartesian
-- functor  emit : Free Σ → Code Σ  (Codegen.Functor).
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Codegen.Category (Σ : Sig) where

open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian.Bundle using (CartesianCategory)

open import Syntax.Ty
open import Codegen.Block Σ
open import Codegen.Unfold Σ

private
  variable
    X : Ty → Set
    A B C D : Obj

------------------------------------------------------------------------
-- Equality of code

infix 4 _≈_
_≈_ : (f g : Code A B) → Set
_≈_ {A} f g = run f (generic A) ≡ run g (generic A)

-- Equal code computes equal dataflow on every input.
≈-run : {f g : Code A B} → f ≈ g → (t : All (Tm X) A) → run f t ≡ run g t
≈-run {A = A} {B = B} {f = f} {g = g} e t =
  trans (run-generic f t) (trans (cong (mapAll (bind (lookup t)) {B}) e) (sym (run-generic g t)))

-- ... and conversely, it suffices to check the generic input.
run-≈ : {f g : Code A B} → (∀ {X} (t : All (Tm X) A) → run f t ≡ run g t) → f ≈ g
run-≈ e = e _

------------------------------------------------------------------------
-- Category

_∘C_ : Code B C → Code A B → Code A C
g ∘C f = seq f g

all-𝟙 : ∀ {p} {P : Ty → Set p} (v : All P 𝟙) → v ≡ ⟨⟩
all-𝟙 ⟨⟩ = refl

all-η : ∀ {p} {P : Ty → Set p} (v : All P (A ⊗ B)) → v ≡ (fst v , snd v)
all-η (a , b) = refl

Code-cat : Category 0ℓ 0ℓ 0ℓ
Code-cat = record
  { Obj       = Obj
  ; _⇒_       = Code
  ; _≈_       = _≈_
  ; id        = idC
  ; _∘_       = _∘C_
  ; assoc     = λ {_ _ _ _ f g h} → assoc f g h _
  ; sym-assoc = λ {_ _ _ _ f g h} → sym (assoc f g h _)
  ; identityˡ = λ {_ _ f} → trans (run-seq f idC _) (run-id _ _)
  ; identityʳ = λ {A _ f} → trans (run-seq idC f _) (cong (run f) (run-id A _))
  ; identity² = λ {A} → trans (run-seq idC idC _) (cong (run idC) (run-id A _))
  ; equiv     = record { refl = refl ; sym = sym ; trans = trans }
  ; ∘-resp-≈  = λ {_ _ _ f h g i} e₁ e₂ →
      trans (run-seq g f _)
     (trans (cong (run f) e₂)
     (trans (≈-run {f = f} {g = h} e₁ _)
            (sym (run-seq i h _))))
  }
  where
    assoc : ∀ {A B C D} (f : Code A B) (g : Code B C) (h : Code C D) (t : All (Tm X) A) →
            run (seq f (seq g h)) t ≡ run (seq (seq f g) h) t
    assoc f g h t =
      trans (run-seq f (seq g h) t)
     (trans (run-seq g h _)
     (trans (cong (run h) (sym (run-seq f g t)))
            (sym (run-seq (seq f g) h t))))

------------------------------------------------------------------------
-- Cartesian structure

open import Categories.Category.Cartesian Code-cat using (Cartesian)

Code-cartesian : Cartesian
Code-cartesian = record
  { terminal = record
    { ⊤             = 𝟙
    ; ⊤-is-terminal = record
      { !        = !C
      ; !-unique = λ f → sym (all-𝟙 _)
      }
    }
  ; products = record
    { product = λ {A} {B} → record
      { A×B      = A ⊗ B
      ; π₁       = π₁C
      ; π₂       = π₂C
      ; ⟨_,_⟩    = pair
      ; project₁ = λ {_ h i} →
          trans (run-seq (pair h i) π₁C _)
         (trans (run-π₁ A B _) (cong fst (run-pair h i _)))
      ; project₂ = λ {_ h i} →
          trans (run-seq (pair h i) π₂C _)
         (trans (run-π₂ A B _) (cong snd (run-pair h i _)))
      ; unique   = λ {_ h i j} e₁ e₂ →
          trans (run-pair i j _)
         (trans (cong₂ _,_
                   (trans (sym e₁) (trans (run-seq h π₁C _) (run-π₁ A B _)))
                   (trans (sym e₂) (trans (run-seq h π₂C _) (run-π₂ A B _))))
                (sym (all-η _)))
      }
    }
  }

CodeCC : CartesianCategory 0ℓ 0ℓ 0ℓ
CodeCC = record { U = Code-cat ; cartesian = Code-cartesian }
