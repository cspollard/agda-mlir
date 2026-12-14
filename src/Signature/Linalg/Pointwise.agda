{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Pointwise equality in the linalg reference model.
--
-- Tensors are functions, and --safe has no function extensionality,
-- so rewrites whose two sides agree only entry by entry (e.g. ones
-- that compose index maps) are proven up to
--
--   x ≋⟨ A ⟩ y :  equal scalars, equal entries of tensors, componentwise.
--
-- Every morphism respects ≋ (⟦⟧-resp), since the generators use their
-- tensor arguments only by reading entries.
------------------------------------------------------------------------

open import Algebra.Bundles.Raw using (RawSemiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)

module Signature.Linalg.Pointwise {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R) where

open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Unit.Polymorphic.Base using (⊤)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)

open import Syntax.Ty
open import Linear.Index using (Prod; P; foldᴾ; foldᴾ-cong; eqᴾ; ⌜_⌝; _⇒ⁱ_)
import Linear.Index as I
open import Linear.Index.Affine using (⟦_⟧ᵃ)
open import Linear.Sum.Base using (∑-cong≡)
import Linear.Einsum.Base
open import Signature.Linalg
open Reference R ops
open import Syntax.Free Linalg as F using (_⇒_)

private
  variable
    A B : Obj

------------------------------------------------------------------------
-- The relation

Eq : ∀ A → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → Set c
Eq 𝟙              _       _       = ⊤
Eq (‵ scalar s)   x       y       = x ≡ y
Eq (‵ tensor S s) x       y       = ∀ p → x p ≡ y p
Eq (A × B)        (a , b) (c , d) = Eq A a c ∧ Eq B b d

syntax Eq A x y = x ≋⟨ A ⟩ y

≋-refl : ∀ A (x : ⟦ A ⟧ₒ) → x ≋⟨ A ⟩ x
≋-refl 𝟙              _       = _
≋-refl (‵ scalar s)   x       = refl
≋-refl (‵ tensor S s) x       = λ p → refl
≋-refl (A × B)        (a , b) = ≋-refl A a , ≋-refl B b

≋-sym : ∀ A {x y : ⟦ A ⟧ₒ} → x ≋⟨ A ⟩ y → y ≋⟨ A ⟩ x
≋-sym 𝟙              _  = _
≋-sym (‵ scalar s)   e  = sym e
≋-sym (‵ tensor S s) e  = λ p → sym (e p)
≋-sym (A × B) {_ , _} {_ , _} (e₁ , e₂) = ≋-sym A e₁ , ≋-sym B e₂

≋-trans : ∀ A {x y z : ⟦ A ⟧ₒ} → x ≋⟨ A ⟩ y → y ≋⟨ A ⟩ z → x ≋⟨ A ⟩ z
≋-trans 𝟙              _         _         = _
≋-trans (‵ scalar s)   e         e′        = trans e e′
≋-trans (‵ tensor S s) e         e′        = λ p → trans (e p) (e′ p)
≋-trans (A × B) {_ , _} {_ , _} {_ , _} (e₁ , e₂) (e₁′ , e₂′) = ≋-trans A e₁ e₁′ , ≋-trans B e₂ e₂′

------------------------------------------------------------------------
-- Every morphism respects it

gatherAll-resp : ∀ {s Z Ss} (fs : Maps Z Ss) {xs ys : ⟦ Ins Ss s ⟧ₒ} →
                 xs ≋⟨ Ins Ss s ⟩ ys → ∀ z → gatherAll fs xs z ≡ gatherAll fs ys z
gatherAll-resp []       e         z = refl
gatherAll-resp (f ∷ fs) {_ , _} {_ , _} (e , es) z =
  cong₂ _,_ (e (⟦ f ⟧ᵃ z)) (gatherAll-resp fs es z)

combine-resp : ∀ s c {Z T} (g : Z ⇒ⁱ T) {v w : P Z → _} → (∀ z → v z ≡ w z) →
               ∀ t → combine s c g v t ≡ combine s c g w t
combine-resp s sumᶜ {Z} g e t =
  ∑-cong≡ (R s) ⌜ Z ⌝ (λ z → cong (RawSemiring._*_ (R s) _) (e z))
combine-resp s maxᶜ {Z} {T} g {v} {w} e t =
  foldᴾ-cong _ _ Z (λ z → pick (eqᴾ T t (I.⟦ g ⟧ z)) (e z))
  where
  pick : ∀ b {x y m} → x ≡ y → (if b then x else m) ≡ (if b then y else m)
  pick Data.Bool.Base.true  q = q
  pick Data.Bool.Base.false q = refl

gen-resp : ∀ (g : Linalg A B) {x y} → x ≋⟨ A ⟩ y → ⟦ g ⟧ᴳ x ≋⟨ B ⟩ ⟦ g ⟧ᴳ y
gen-resp (map s fs b)           e = λ z → cong Ar.⟦ b ⟧ (gatherAll-resp fs e z)
gen-resp (reduce s c g)         e = combine-resp s c g e
gen-resp (scatterᵃ s {Z} g)     e = λ t → ∑-cong≡ (R s) ⌜ Z ⌝ (λ z → cong (RawSemiring._*_ (R s) _) (e z))
gen-resp (mapReduce s c fs g b) e =
  combine-resp s c g (λ z → cong Ar.⟦ b ⟧ (gatherAll-resp fs e z))

⟦⟧-resp : ∀ (f : A ⇒ B) {x y} → x ≋⟨ A ⟩ y → ⟦ f ⟧ x ≋⟨ B ⟩ ⟦ f ⟧ y
⟦⟧-resp F.id          e = e
⟦⟧-resp (f F.∘ g)     e = ⟦⟧-resp f (⟦⟧-resp g e)
⟦⟧-resp (F.gen g)     e = gen-resp g e
⟦⟧-resp F.!           e = _
⟦⟧-resp F.π₁ {_ , _} {_ , _} (e , _) = e
⟦⟧-resp F.π₂ {_ , _} {_ , _} (_ , e) = e
⟦⟧-resp F.⟨ f , g ⟩   e = ⟦⟧-resp f e , ⟦⟧-resp g e

------------------------------------------------------------------------
-- Equality in a quotient of the free category (Syntax.Free.Quotient)
-- by a theory Th whose axioms are sound for ≋: equal morphisms send
-- ≋-related inputs to ≋-related outputs.  (This is Interpret.Over of
-- Syntax.Free.Universal for the pointwise equality, written out: the
-- categorical form needs the objects of a Setoids model to agree with
-- ⟦_⟧ₒ only up to a cast, as for Codegen.Functor.)

module Respects (Th : F.Theory)
                (sound : ∀ {A B} {f g : A ⇒ B} → Th f g →
                         ∀ {x y} → x ≋⟨ A ⟩ y → ⟦ f ⟧ x ≋⟨ B ⟩ ⟦ g ⟧ y) where
  import Syntax.Free.Quotient Linalg Th as Q

  resp-≈ : ∀ {A B} {f g : A ⇒ B} → f Q.≈ g →
              ∀ {x y} → x ≋⟨ A ⟩ y → ⟦ f ⟧ x ≋⟨ B ⟩ ⟦ g ⟧ y
  resp-≈ (Q.axiom a)                    e = sound a e
  resp-≈ (Q.≈-refl {f = f})             e = ⟦⟧-resp f e
  resp-≈ {A} {B} (Q.≈-sym p)            e = ≋-sym B (resp-≈ p (≋-sym A e))
  resp-≈ {A} {B} (Q.≈-trans p q) {_} {y} e = ≋-trans B (resp-≈ p e) (resp-≈ q (≋-refl A y))
  resp-≈ (Q.∘-resp-≈ p q)               e = resp-≈ p (resp-≈ q e)
  resp-≈ (Q.assoc {f = f} {g} {h})      e = ⟦⟧-resp (h F.∘ (g F.∘ f)) e
  resp-≈ (Q.identityˡ {f = f})          e = ⟦⟧-resp f e
  resp-≈ (Q.identityʳ {f = f})          e = ⟦⟧-resp f e
  resp-≈ (Q.!-unique f)                 e = _
  resp-≈ (Q.project₁ {f = f})           e = ⟦⟧-resp f e
  resp-≈ (Q.project₂ {g = g})           e = ⟦⟧-resp g e
  resp-≈ {A} {B × C} (Q.unique p q)     e =
    ≋-sym B (resp-≈ p (≋-sym A e)) , ≋-sym C (resp-≈ q (≋-sym A e))
