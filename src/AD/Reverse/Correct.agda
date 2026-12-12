{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Correctness of reverse-mode AD (AD.Reverse): the reverse derivative
-- is the transpose of the forward derivative, wherever the program is
-- defined.
--
-- Fix a set-valued semantics of the signature, a semiring K, and an
-- inner product on each base type with values in K.  Extend the inner
-- product to every object (0 on 𝟙, sums on products).  Define, by
-- structural recursion on syntax,
--
--   T f x v    the forward derivative (pushforward) of f at x along v:
--              the chain rule for ∘, componentwise for pairs and
--              projections, and each generator's derivative Tᴳ;
--   Def f x    f is defined at x: every generator met while evaluating
--              f at x is at a point of its domain (Defᴳ: e.g. a divisor
--              apart from 0, a log argument positive).
--
-- Theorem (correct): for every f whose reverse derivative exists,
--
--   Def f x  →  ⟨ R f (x , b) , v ⟩ ≈ ⟨ b , T f x v ⟩
--
-- given, for each base type, that zero and plus denote 0 and + under
-- the inner product, and for each generator the same statement (its
-- rule is the transpose of its derivative on its domain).  Domain
-- conditions are hypotheses of the generator obligations and are
-- threaded, never assumed: Def is what a caller must establish.
------------------------------------------------------------------------

open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Syntax.Sig using (Sig)
open import Syntax.Ty
import Syntax.Free as Fr
open import Algebra.Bundles using (Semiring)
open import Level using (Level; _⊔_; suc)

module AD.Reverse.Correct {Σ : Sig}
  (zeroᵗ : ∀ t → Maybe (Fr._⇒_ Σ 𝟙 (‵ t)))
  (plusᵗ : ∀ t → Maybe (Fr._⇒_ Σ (‵ t × ‵ t) (‵ t)))
  (Rᴳ : ∀ {A B} → Σ A B → Maybe (Fr._⇒_ Σ (A × B) A))
  {c k ℓk} (K : Semiring k ℓk)
  (⟦_⟧ᵀ : Ty → Set c)
  where

open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Category.Monoidal.Instance.Sets using (module Product)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst)
import Algebra.Properties.CommutativeSemigroup as CSProps

open import AD.Reverse zeroᵗ plusᵗ Rᴳ using (R; zero; plus; 0̂)
open import Syntax.Free Σ hiding (Δ; _≈_)

SetsCC : CartesianCategory (suc c) c c
SetsCC = record { U = Sets c ; cartesian = Product.Sets-is }

open import Syntax.Free.Universal Σ SetsCC ⟦_⟧ᵀ using (⟦_⟧ₒ; Gens; module Interpret)

open Semiring K renaming (Carrier to Kc) hiding (zero)
open CSProps +-commutativeSemigroup using (interchange)

private
  variable
    A B C : Obj

module Model (⟦_⟧ᴳ : Gens) {d : Level}
  (dotᵗ : ∀ t → ⟦ t ⟧ᵀ → ⟦ t ⟧ᵀ → Kc)
  (Tᴳ   : ∀ {A B} → Σ A B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ)
  (Defᴳ : ∀ {A B} → Σ A B → ⟦ A ⟧ₒ → Set d)
  where

  open Interpret ⟦_⟧ᴳ using (⟦_⟧)

  ----------------------------------------------------------------------
  -- Inner products, forward derivatives, domains

  dot : ∀ A → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → Kc
  dot 𝟙       _       _         = 0#
  dot (‵ t)   x       y         = dotᵗ t x y
  dot (A × B) (x , y) (x′ , y′) = dot A x x′ + dot B y y′

  T : A ⇒ B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
  T id        x v = v
  T (g ∘ f)   x v = T g (⟦ f ⟧ x) (T f x v)
  T (gen σ)   x v = Tᴳ σ x v
  T !         x v = tt
  T π₁        x v = proj₁ v
  T π₂        x v = proj₂ v
  T ⟨ f , g ⟩ x v = T f x v , T g x v

  Def : A ⇒ B → ⟦ A ⟧ₒ → Set d
  Def (g ∘ f)   x = Def f x ∧ Def g (⟦ f ⟧ x)
  Def (gen σ)   x = Defᴳ σ x
  Def ⟨ f , g ⟩ x = Def f x ∧ Def g x
  Def _         x = ⊤

  ----------------------------------------------------------------------
  -- What is to be shown, for possibly missing morphisms

  -- zero denotes 0, plus denotes +, R f is the transpose of T f.
  ZOK : ∀ A → Maybe (𝟙 ⇒ A) → Set (c ⊔ ℓk)
  ZOK A nothing  = ⊤
  ZOK A (just z) = ∀ v → dot A (⟦ z ⟧ tt) v ≈ 0#

  POK : ∀ A → Maybe (A × A ⇒ A) → Set (c ⊔ ℓk)
  POK A nothing  = ⊤
  POK A (just p) = ∀ a a′ v → dot A (⟦ p ⟧ (a , a′)) v ≈ dot A a v + dot A a′ v

  OK : (f : A ⇒ B) → Maybe (A × B ⇒ A) → Set (c ⊔ d ⊔ ℓk)
  OK f nothing  = ⊤
  OK {A} {B} f (just r) =
    ∀ x b v → Def f x → dot A (⟦ r ⟧ (x , b)) v ≈ dot B b (T f x v)

  ----------------------------------------------------------------------
  -- The theorem, given the base types' and generators' obligations

  module Proof
    (zeroOK : ∀ t → ZOK (‵ t) (zeroᵗ t))
    (plusOK : ∀ t → POK (‵ t) (plusᵗ t))
    (genOK  : ∀ {A B} (σ : Σ A B) → OK (gen σ) (Rᴳ σ))
    where

    zeroAll : ∀ A → ZOK A (zero A)
    zeroAll 𝟙       = λ v → refl
    zeroAll (‵ t)   = zeroOK t
    zeroAll (A × B) = pair (zero A) (zeroAll A) (zero B) (zeroAll B)
      where
        pair : (m : Maybe (𝟙 ⇒ A)) → ZOK A m → (n : Maybe (𝟙 ⇒ B)) → ZOK B n →
               ZOK (A × B) (m >>= λ a → n >>= λ b → just ⟨ a , b ⟩)
        pair nothing  _  _        _  = tt
        pair (just a) _  nothing  _  = tt
        pair (just a) za (just b) zb = λ { (v , w) → trans (+-cong (za v) (zb w)) (+-identityˡ 0#) }

    plusAll : ∀ A → POK A (plus A)
    plusAll 𝟙       = λ a a′ v → sym (+-identityˡ 0#)
    plusAll (‵ t)   = plusOK t
    plusAll (A × B) = pair (plus A) (plusAll A) (plus B) (plusAll B)
      where
        pair : (m : Maybe (A × A ⇒ A)) → POK A m → (n : Maybe (B × B ⇒ B)) → POK B n →
               POK (A × B) (m >>= λ p → n >>= λ q →
                 just ⟨ p ∘ ⟨ π₁ ∘ π₁ , π₁ ∘ π₂ ⟩ , q ∘ ⟨ π₂ ∘ π₁ , π₂ ∘ π₂ ⟩ ⟩)
        pair nothing  _  _        _  = tt
        pair (just p) _  nothing  _  = tt
        pair (just p) pa (just q) pb = λ { (a , b) (a′ , b′) (v , w) →
          trans (+-cong (pa a a′ v) (pb b b′ w)) (interchange _ _ _ _) }

    private
      -- R !: the zero cotangent.
      bang : (m : Maybe (𝟙 ⇒ A)) → ZOK A m →
             OK {A} ! (m >>= λ z → just (z ∘ !))
      bang nothing  _  = tt
      bang (just z) zz = λ x b v _ → zz v

      proj1 : (m : Maybe (𝟙 ⇒ B)) → ZOK B m →
              OK {A × B} π₁ ((m >>= λ z → just (z ∘ !)) >>= λ z → just ⟨ π₂ , z ⟩)
      proj1 nothing  _  = tt
      proj1 (just z) zz = λ { x b (v , w) _ → trans (+-congˡ (zz w)) (+-identityʳ _) }

      proj2 : (m : Maybe (𝟙 ⇒ A)) → ZOK A m →
              OK {A × B} π₂ ((m >>= λ z → just (z ∘ !)) >>= λ z → just ⟨ z , π₂ ⟩)
      proj2 nothing  _  = tt
      proj2 (just z) zz = λ { x b (v , w) _ → trans (+-congʳ (zz v)) (+-identityˡ _) }

      -- The chain rule: the transpose of a composite.
      comp : (g : B ⇒ C) (f : A ⇒ B) →
             (m : Maybe (A × B ⇒ A)) → OK f m → (n : Maybe (B × C ⇒ B)) → OK g n →
             OK (g ∘ f) (m >>= λ Rf → n >>= λ Rg →
                         just (Rf ∘ ⟨ π₁ , Rg ∘ ⟨ f ∘ π₁ , π₂ ⟩ ⟩))
      comp g f nothing   _   _         _   = tt
      comp g f (just Rf) _   nothing   _   = tt
      comp g f (just Rf) okf (just Rg) okg = λ x b v df,dg →
        trans (okf x (⟦ Rg ⟧ (⟦ f ⟧ x , b)) v (proj₁ df,dg))
              (okg (⟦ f ⟧ x) b (T f x v) (proj₂ df,dg))

      -- Pairing: cotangents of the two components are added.
      pairing : (f : C ⇒ A) (g : C ⇒ B) →
                (m : Maybe (C × A ⇒ C)) → OK f m → (n : Maybe (C × B ⇒ C)) → OK g n →
                (p : Maybe (C × C ⇒ C)) → POK C p →
                OK ⟨ f , g ⟩ (m >>= λ Rf → n >>= λ Rg → p >>= λ q →
                              just (q ∘ ⟨ Rf ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩ , Rg ∘ ⟨ π₁ , π₂ ∘ π₂ ⟩ ⟩))
      pairing f g nothing   _   _         _   _        _  = tt
      pairing f g (just Rf) _   nothing   _   _        _  = tt
      pairing f g (just Rf) _   (just Rg) _   nothing  _  = tt
      pairing {C} f g (just Rf) okf (just Rg) okg (just q) pq = λ { x (b , b′) v (df , dg) →
        trans (pq (⟦ Rf ⟧ (x , b)) (⟦ Rg ⟧ (x , b′)) v)
              (+-cong (okf x b v df) (okg x b′ v dg)) }

    correct : (f : A ⇒ B) → OK f (R f)
    correct id                = λ x b v _ → refl
    correct (g ∘ f)           = comp g f (R f) (correct f) (R g) (correct g)
    correct (gen σ)           = genOK σ
    correct {A} !             = bang (zero A) (zeroAll A)
    correct {A × B} π₁        = proj1 (zero B) (zeroAll B)
    correct {A × B} π₂        = proj2 (zero A) (zeroAll A)
    correct {C} ⟨ f , g ⟩     =
      pairing f g (R f) (correct f) (R g) (correct g) (plus C) (plusAll C)

    -- The same, for a reverse derivative known to exist.
    correct-just : (f : A ⇒ B) {r : A × B ⇒ A} → R f ≡ just r →
                   ∀ x b v → Def f x → dot A (⟦ r ⟧ (x , b)) v ≈ dot B b (T f x v)
    correct-just f e = subst (OK f) e (correct f)
