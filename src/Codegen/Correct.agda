{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Correctness of code generation.
--
-- Fix any interpretation of base types V and of the generators in Sets
-- (e.g. the reference semantics over a raw semiring).  Evaluating
-- code in that model gives
--
--   Sem : Code A B → All V A → All V B
--
-- which depends only on dataflow (so respects ≈ by definition) and
-- preserves the cartesian structure.  The theorem: generating code and
-- evaluating it is the reference interpretation,
--
--   toS (Sem (emit f) w) ≡ ⟦ f ⟧ (toS w).
--
-- The reference interpretation is over an *abstract* model, so for a
-- float carrier this says only that the emitted ops are the ones the
-- reference semantics names; agreement with the machine is then up to
-- floating-point effects.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Ty

module Codegen.Correct (Σ : Sig) {c} (V : Ty → Set c) where

open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Category.Monoidal.Instance.Sets using (module Product)
open import Data.Product.Base as × using (_,_)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; cong₂)
import Level

open import Syntax.Free Σ as F using (_⇒_)
open import Codegen.Block Σ
open import Codegen.Unfold Σ
open import Codegen.Category Σ using (_≈_; all-𝟙)
open import Codegen.Functor Σ using
  (emit; emit-id; emit-∘; emit-gen; emit-!; emit-π₁; emit-π₂; emit-⟨⟩)

SetsCC : CartesianCategory (Level.suc c) c c
SetsCC = record { U = Sets c ; cartesian = Product.Sets-is }

open import Syntax.Free.Universal Σ SetsCC V using (⟦_⟧ₒ; Gens; module Interpret)

private
  variable
    A B C : Obj

------------------------------------------------------------------------
-- All V A is isomorphic to the interpretation of A in Sets.

toS : All V A → ⟦ A ⟧ₒ
toS ⟨⟩      = _
toS (‵ x)   = x
toS (a , b) = toS a , toS b

fromS : ∀ A → ⟦ A ⟧ₒ → All V A
fromS 𝟙       _       = ⟨⟩
fromS (‵ t)   x       = ‵ x
fromS (A × B) (a , b) = fromS A a , fromS B b

toS-fromS : ∀ A (x : ⟦ A ⟧ₒ) → toS (fromS A x) ≡ x
toS-fromS 𝟙       _       = refl
toS-fromS (‵ t)   x       = refl
toS-fromS (A × B) (a , b) = cong₂ _,_ (toS-fromS A a) (toS-fromS B b)

fromS-toS : ∀ A (v : All V A) → fromS A (toS v) ≡ v
fromS-toS _ ⟨⟩      = refl
fromS-toS _ (‵ x)   = refl
fromS-toS _ (a , b) = cong₂ _,_ (fromS-toS _ a) (fromS-toS _ b)

------------------------------------------------------------------------

module Correct (⟦_⟧ᴳ : Gens) where
  open Interpret ⟦_⟧ᴳ using (⟦_⟧)

  -- The generators, acting on leaf tuples.
  gᴬ : Σ A B → All V A → All V B
  gᴬ {A} {B} s w = fromS B (⟦ s ⟧ᴳ (toS w))

  ----------------------------------------------------------------------
  -- Evaluating terms (the algebra of the free monad Tm)

  module _ {X : Ty → Set} (η : ∀ {t} → X t → V t) where
    mutual
      ev : ∀ {t} → Tm X t → V t
      ev (var x)        = η x
      ev (app s args l) = lookup (gᴬ s (evAll args)) l

      evAll : ∀ {A} → All (Tm X) A → All V A
      evAll ⟨⟩      = ⟨⟩
      evAll (‵ x)   = ‵ ev x
      evAll (a , b) = evAll a , evAll b

    evAll-mapAll : ∀ A (v : All (Tm X) A) → evAll v ≡ mapAll ev {A} v
    evAll-mapAll _ ⟨⟩      = refl
    evAll-mapAll _ (‵ x)   = refl
    evAll-mapAll _ (a , b) = cong₂ _,_ (evAll-mapAll _ a) (evAll-mapAll _ b)

  module _ {X : Ty → Set} {η η′ : ∀ {t} → X t → V t} (e : ∀ {t} (x : X t) → η x ≡ η′ x) where
    mutual
      ev-cong : ∀ {t} (m : Tm X t) → ev η m ≡ ev η′ m
      ev-cong (var x)        = e x
      ev-cong (app s args l) = cong (λ a → lookup (gᴬ s a) l) (evAll-cong args)

      evAll-cong : ∀ {A} (v : All (Tm X) A) → evAll η v ≡ evAll η′ v
      evAll-cong ⟨⟩      = refl
      evAll-cong (‵ x)   = cong ‵_ (ev-cong x)
      evAll-cong (a , b) = cong₂ _,_ (evAll-cong a) (evAll-cong b)

  module _ {X Y : Ty → Set} (η : ∀ {t} → Y t → V t) (σ : ∀ {t} → X t → Tm Y t) where
    mutual
      ev-bind : ∀ {t} (m : Tm X t) → ev η (bind σ m) ≡ ev (λ x → ev η (σ x)) m
      ev-bind (var x)        = refl
      ev-bind (app s args l) = cong (λ a → lookup (gᴬ s a) l) (evAll-bindAll args)

      evAll-bindAll : ∀ {A} (v : All (Tm X) A) → evAll η (bindAll σ v) ≡ evAll (λ x → ev η (σ x)) v
      evAll-bindAll ⟨⟩      = refl
      evAll-bindAll (‵ x)   = cong ‵_ (ev-bind x)
      evAll-bindAll (a , b) = cong₂ _,_ (evAll-bindAll a) (evAll-bindAll b)

  ----------------------------------------------------------------------
  -- Semantics of code

  Sem : Code A B → All V A → All V B
  Sem {A} {B} f w = mapAll (ev (lookup w)) {B} (run f (generic A))

  -- Sem only sees dataflow, so it respects ≈.
  Sem-resp-≈ : {f g : Code A B} → f ≈ g → ∀ w → Sem f w ≡ Sem g w
  Sem-resp-≈ {B = B} e w = cong (mapAll (ev (lookup w)) {B}) e

  private
    ev-generic : ∀ A (w : All V A) → mapAll (ev (lookup w)) {A} (generic A) ≡ w
    ev-generic A w = trans (mapAll-tabulate (ev (lookup w)) A var) (tabulate-lookup A w)

  Sem-id : (w : All V A) → Sem idC w ≡ w
  Sem-id {A} w = trans (cong (mapAll (ev (lookup w)) {A}) (run-id A (generic A))) (ev-generic A w)

  Sem-seq : (f : Code A B) (g : Code B C) (w : All V A) → Sem (seq f g) w ≡ Sem g (Sem f w)
  Sem-seq {A} {B} {C} f g w =
    trans (cong (mapAll evw {C}) (run-seq f g (generic A)))
   (trans (cong (mapAll evw {C}) (run-generic g (run f (generic A))))
   (trans (mapAll-∘ evw (bind (lookup (run f (generic A)))) C (run g (generic B)))
          (mapAll-cong (λ m → trans (ev-bind (lookup w) (lookup (run f (generic A))) m)
                                    (ev-cong (λ l → sym (lookup-mapAll evw B (run f (generic A)) l)) m))
                       C (run g (generic B)))))
    where evw = ev (lookup w)

  Sem-pair : (f : Code C A) (g : Code C B) (w : All V C) → Sem (pair f g) w ≡ (Sem f w , Sem g w)
  Sem-pair {C} {A} {B} f g w = cong (mapAll (ev (lookup w)) {A × B}) (run-pair f g (generic C))

  Sem-π₁ : (w : All V (A × B)) → Sem (π₁C {A} {B}) w ≡ fst w
  Sem-π₁ {A} {B} (a , b) =
    trans (cong (mapAll (ev (lookup (a , b))) {A}) (run-π₁ A B (generic (A × B))))
   (trans (mapAll-tabulate (ev (lookup (a , b))) A (λ l → var (left l)))
          (tabulate-lookup A a))

  Sem-π₂ : (w : All V (A × B)) → Sem (π₂C {A} {B}) w ≡ snd w
  Sem-π₂ {A} {B} (a , b) =
    trans (cong (mapAll (ev (lookup (a , b))) {B}) (run-π₂ A B (generic (A × B))))
   (trans (mapAll-tabulate (ev (lookup (a , b))) B (λ l → var (right l)))
          (tabulate-lookup B b))

  Sem-gen : (s : Σ A B) (w : All V A) → Sem (genC s) w ≡ gᴬ s w
  Sem-gen {A} {B} s w =
    trans (cong (mapAll evw {B}) (run-gen A B s (generic A)))
   (trans (mapAll-tabulate evw B (app s (generic A)))
   (trans (tabulate-lookup B _)
          (cong (gᴬ s) (trans (evAll-mapAll (lookup w) A (generic A)) (ev-generic A w)))))
    where evw = ev (lookup w)

  ----------------------------------------------------------------------
  -- The theorem

  correct : (f : A ⇒ B) (w : All V A) → toS (Sem (emit f) w) ≡ ⟦ f ⟧ (toS w)
  correct F.id w = cong toS (trans (cong (λ c → Sem c w) emit-id) (Sem-id w))
  correct (f F.∘ g) w =
    trans (cong toS (trans (cong (λ c → Sem c w) (emit-∘ f g)) (Sem-seq (emit g) (emit f) w)))
   (trans (correct f (Sem (emit g) w))
          (cong ⟦ f ⟧ (correct g w)))
  correct {A} {B} (F.gen s) w =
    trans (cong toS (trans (cong (λ c → Sem c w) (emit-gen s)) (Sem-gen s w)))
          (toS-fromS B _)
  correct F.! w = refl
  correct F.π₁ w =
    trans (cong toS (trans (cong (λ c → Sem c w) emit-π₁) (Sem-π₁ w))) (lemma w)
    where lemma : ∀ {A B} (w : All V (A × B)) → toS (fst w) ≡ ×.proj₁ (toS w)
          lemma (a , b) = refl
  correct F.π₂ w =
    trans (cong toS (trans (cong (λ c → Sem c w) emit-π₂) (Sem-π₂ w))) (lemma w)
    where lemma : ∀ {A B} (w : All V (A × B)) → toS (snd w) ≡ ×.proj₂ (toS w)
          lemma (a , b) = refl
  correct F.⟨ f , g ⟩ w =
    trans (cong toS (trans (cong (λ c → Sem c w) (emit-⟨⟩ f g)) (Sem-pair (emit f) (emit g) w)))
          (cong₂ _,_ (correct f w) (correct g w))

  -- The same, stated on the interpretation of A.
  correct′ : (f : A ⇒ B) (x : ⟦ A ⟧ₒ) → toS (Sem (emit f) (fromS A x)) ≡ ⟦ f ⟧ x
  correct′ {A} f x = trans (correct f (fromS A x)) (cong ⟦ f ⟧ (toS-fromS A x))
