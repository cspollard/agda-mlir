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
--
-- The same theorem holds for Rᵒ, the reverse derivative with symbolic
-- zeros (correctᵒ), given in addition that every generator flagged by
-- Zᴳ has a null derivative (its pairing with every cotangent is 0).
-- The proof is about inner products only: a symbolic cotangent is
-- paired with a tangent by dotᶜ (𝟘 ↦ 0), and R′ f p c is shown to be
-- the transpose of T f at p, as R f was.
------------------------------------------------------------------------

open import Data.Bool.Base using (Bool; true; false)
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
  (Zᴳ : ∀ {A B} → Σ A B → Bool)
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

open import AD.Reverse zeroᵗ plusᵗ Rᴳ Zᴳ
  using (R; zero; plus; 0̂; SCot; 𝟘; ⟪_⟫; _,ᶜ_; pairᶜ; fstᶜ; sndᶜ; mat; addᶜ; addˡ; add⁺; genᶜ; R′; R⁺; Rᵒ)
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

  -- A null tangent: its pairing with every cotangent is 0.
  Null : ∀ B → ⟦ B ⟧ₒ → Set (c ⊔ ℓk)
  Null 𝟙       _       = ⊤
  Null (‵ t)   w       = ∀ b → dotᵗ t b w ≈ 0#
  Null (A × B) (w , w′) = Null A w ∧ Null B w′

  -- What Zᴳ promises.
  ZT : Bool → Σ A B → Set (c ⊔ ℓk)
  ZT false σ = ⊤
  ZT {A} {B} true σ = ∀ a v → Null B (Tᴳ σ a v)

  -- Pairing a symbolic cotangent with a tangent.
  dotᶜ : ∀ {X A} → SCot X A → ⟦ X ⟧ₒ → ⟦ A ⟧ₒ → Kc
  dotᶜ 𝟘        x v       = 0#
  dotᶜ {A = A} ⟪ m ⟫ x v = dot A (⟦ m ⟧ x) v
  dotᶜ (c ,ᶜ d) x (v , w) = dotᶜ c x v + dotᶜ d x w

  ----------------------------------------------------------------------
  -- The theorem, given the base types' and generators' obligations

  module Proof
    (zeroOK : ∀ t → ZOK (‵ t) (zeroᵗ t))
    (plusOK : ∀ t → POK (‵ t) (plusᵗ t))
    (genOK  : ∀ {A B} (σ : Σ A B) → OK (gen σ) (Rᴳ σ))
    (zgOK   : ∀ {A B} (σ : Σ A B) → ZT (Zᴳ σ) σ)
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

    --------------------------------------------------------------------
    -- Symbolic zeros

    private
      variable
        X : Obj

      dot-null : ∀ B b w → Null B w → dot B b w ≈ 0#
      dot-null 𝟙       b        w        n        = refl
      dot-null (‵ t)   b        w        n        = n b
      dot-null (A × B) (b , b′) (w , w′) (n , n′) =
        trans (+-cong (dot-null A b w n) (dot-null B b′ w′ n′)) (+-identityˡ 0#)

      dotᶜ-null : ∀ {B} (c : SCot X B) x w → Null B w → dotᶜ c x w ≈ 0#
      dotᶜ-null 𝟘        x w        n        = refl
      dotᶜ-null {B = B} ⟪ m ⟫ x w n = dot-null B (⟦ m ⟧ x) w n
      dotᶜ-null (c ,ᶜ d) x (w , w′) (n , n′) =
        trans (+-cong (dotᶜ-null c x w n) (dotᶜ-null d x w′ n′)) (+-identityˡ 0#)

      dotᶜ-𝟙 : (c : SCot X 𝟙) → ∀ x → dotᶜ c x tt ≈ 0#
      dotᶜ-𝟙 𝟘     x = refl
      dotᶜ-𝟙 ⟪ m ⟫ x = refl

      pairᶜ-ok : (c : SCot X A) (d : SCot X B) → ∀ x v w →
                 dotᶜ (pairᶜ c d) x (v , w) ≈ dotᶜ c x v + dotᶜ d x w
      pairᶜ-ok 𝟘          𝟘          x v w = sym (+-identityˡ 0#)
      pairᶜ-ok 𝟘          ⟪ n ⟫      x v w = refl
      pairᶜ-ok 𝟘          (d₁ ,ᶜ d₂) x v w = refl
      pairᶜ-ok ⟪ m ⟫      d          x v w = refl
      pairᶜ-ok (c₁ ,ᶜ c₂) d          x v w = refl

      split-ok : (c : SCot X (A × B)) → ∀ x v w →
                 dotᶜ c x (v , w) ≈ dotᶜ (fstᶜ c) x v + dotᶜ (sndᶜ c) x w
      split-ok 𝟘          x v w = sym (+-identityˡ 0#)
      split-ok ⟪ m ⟫      x v w = refl
      split-ok (c₁ ,ᶜ c₂) x v w = refl

      -- mat c denotes c.
      MOK : SCot X A → Maybe (X ⇒ A) → Set (c ⊔ ℓk)
      MOK c₀ nothing      = ⊤
      MOK {A = A} c₀ (just m) = ∀ x v → dot A (⟦ m ⟧ x) v ≈ dotᶜ c₀ x v

      zero-mat : ∀ A (z : Maybe (𝟙 ⇒ A)) → ZOK A z →
                 MOK {X} (𝟘 {A = A}) (z >>= λ z → just (z ∘ !))
      zero-mat A nothing  _  = tt
      zero-mat A (just z) zz = λ x v → zz v

      pair-mat : (c₁ : SCot X A) (c₂ : SCot X B) →
                 (m : Maybe (X ⇒ A)) → MOK c₁ m → (n : Maybe (X ⇒ B)) → MOK c₂ n →
                 MOK (c₁ ,ᶜ c₂) (m >>= λ m → n >>= λ n → just ⟨ m , n ⟩)
      pair-mat c₁ c₂ nothing  _  _        _  = tt
      pair-mat c₁ c₂ (just m) _  nothing  _  = tt
      pair-mat c₁ c₂ (just m) mm (just n) mn = λ { x (v , w) → +-cong (mm x v) (mn x w) }

      mat-ok : (c₀ : SCot X A) → MOK c₀ (mat c₀)
      mat-ok {A = A} 𝟘 = zero-mat A (zero A) (zeroAll A)
      mat-ok ⟪ m ⟫     = λ x v → refl
      mat-ok (c₁ ,ᶜ c₂) = pair-mat c₁ c₂ (mat c₁) (mat-ok c₁) (mat c₂) (mat-ok c₂)

      -- addᶜ denotes +.
      AOK : ∀ A → SCot X A → SCot X A → Maybe (SCot X A) → Set (c ⊔ ℓk)
      AOK A c₁ c₂ nothing  = ⊤
      AOK A c₁ c₂ (just e) = ∀ x v → dotᶜ e x v ≈ dotᶜ c₁ x v + dotᶜ c₂ x v

      add-base : ∀ t (c₁ c₂ : SCot X (‵ t)) →
                 (m : Maybe (X ⇒ ‵ t)) → MOK c₁ m → (n : Maybe (X ⇒ ‵ t)) → MOK c₂ n →
                 (p : Maybe (‵ t × ‵ t ⇒ ‵ t)) → POK (‵ t) p →
                 AOK (‵ t) c₁ c₂ (m >>= λ m → n >>= λ n → p >>= λ p → just ⟪ p ∘ ⟨ m , n ⟩ ⟫)
      add-base t c₁ c₂ nothing  _  _        _  _        _  = tt
      add-base t c₁ c₂ (just m) _  nothing  _  _        _  = tt
      add-base t c₁ c₂ (just m) _  (just n) _  nothing  _  = tt
      add-base t c₁ c₂ (just m) mm (just n) mn (just p) pp = λ x v →
        trans (pp (⟦ m ⟧ x) (⟦ n ⟧ x) v) (+-cong (mm x v) (mn x v))

      add-pair : (c₁ c₂ : SCot X (A × B)) →
                 (e : Maybe (SCot X A)) → AOK A (fstᶜ c₁) (fstᶜ c₂) e →
                 (e′ : Maybe (SCot X B)) → AOK B (sndᶜ c₁) (sndᶜ c₂) e′ →
                 AOK (A × B) c₁ c₂ (e >>= λ e → e′ >>= λ e′ → just (pairᶜ e e′))
      add-pair c₁ c₂ nothing  _  _         _   = tt
      add-pair c₁ c₂ (just e) _  nothing   _   = tt
      add-pair c₁ c₂ (just e) ae (just e′) ae′ = λ { x (v , w) →
        trans (pairᶜ-ok e e′ x v w)
        (trans (+-cong (ae x v) (ae′ x w))
        (trans (interchange _ _ _ _)
               (sym (+-cong (split-ok c₁ x v w) (split-ok c₂ x v w))))) }

      add-ok : ∀ A (c₁ c₂ : SCot X A) → AOK A c₁ c₂ (addᶜ A c₁ c₂)
      addˡ-ok : ∀ A (c₁ c₂ : SCot X A) → AOK A c₁ c₂ (addˡ A c₁ c₂)
      add⁺-ok : ∀ A (c₁ c₂ : SCot X A) → AOK A c₁ c₂ (add⁺ A c₁ c₂)

      add-ok A 𝟘            c₂ = λ x v → sym (+-identityˡ _)
      add-ok A ⟪ m ⟫        c₂ = addˡ-ok A ⟪ m ⟫ c₂
      add-ok A (c₁ ,ᶜ c₁′)  c₂ = addˡ-ok A (c₁ ,ᶜ c₁′) c₂

      addˡ-ok A c₁ 𝟘           = λ x v → sym (+-identityʳ _)
      addˡ-ok A c₁ ⟪ n ⟫       = add⁺-ok A c₁ ⟪ n ⟫
      addˡ-ok A c₁ (c₂ ,ᶜ c₂′) = add⁺-ok A c₁ (c₂ ,ᶜ c₂′)

      add⁺-ok 𝟙       c₁ c₂ = λ x v →
        sym (trans (+-cong (dotᶜ-𝟙 c₁ x) (dotᶜ-𝟙 c₂ x)) (+-identityˡ 0#))
      add⁺-ok (‵ t)   c₁ c₂ =
        add-base t c₁ c₂ (mat c₁) (mat-ok c₁) (mat c₂) (mat-ok c₂) (plusᵗ t) (plusOK t)
      add⁺-ok (A × B) c₁ c₂ =
        add-pair c₁ c₂ (addᶜ A (fstᶜ c₁) (fstᶜ c₂)) (add-ok A (fstᶜ c₁) (fstᶜ c₂))
                       (addᶜ B (sndᶜ c₁) (sndᶜ c₂)) (add-ok B (sndᶜ c₁) (sndᶜ c₂))

      -- R′ f p is the transpose of T f at p.
      ROK : (f : A ⇒ B) → X ⇒ A → SCot X B → Maybe (SCot X A) → Set (c ⊔ d ⊔ ℓk)
      ROK f p c₀ nothing   = ⊤
      ROK f p c₀ (just c′) = ∀ x v → Def f (⟦ p ⟧ x) →
                             dotᶜ c′ x v ≈ dotᶜ c₀ x (T f (⟦ p ⟧ x) v)

      gen-rule : (σ : Σ A B) (p : X ⇒ A) (c₀ : SCot X B) →
                 (m : Maybe (X ⇒ B)) → MOK c₀ m →
                 (r : Maybe (A × B ⇒ A)) → OK (gen σ) r →
                 ROK (gen σ) p c₀ (m >>= λ m → r >>= λ r → just ⟪ r ∘ ⟨ p , m ⟩ ⟫)
      gen-rule σ p c₀ nothing  _  _        _  = tt
      gen-rule σ p c₀ (just m) _  nothing  _  = tt
      gen-rule σ p c₀ (just m) mm (just r) rr = λ x v df →
        trans (rr (⟦ p ⟧ x) (⟦ m ⟧ x) v df) (mm x (Tᴳ σ (⟦ p ⟧ x) v))

      gen-ok : (z : Bool) (σ : Σ A B) → ZT z σ → (p : X ⇒ A) (c₀ : SCot X B) →
               ROK (gen σ) p c₀ (genᶜ z σ p c₀)
      gen-ok true  σ zt p c₀ = λ x v _ →
        sym (dotᶜ-null c₀ x (Tᴳ σ (⟦ p ⟧ x) v) (zt (⟦ p ⟧ x) v))
      gen-ok false σ _  p c₀ =
        gen-rule σ p c₀ (mat c₀) (mat-ok c₀) (Rᴳ σ) (genOK σ)

      comp-ok : (g : B ⇒ C) (f : A ⇒ B) (p : X ⇒ A) (c₀ : SCot X C) →
                (m : Maybe (SCot X B)) → ROK g (f ∘ p) c₀ m →
                (∀ c′ → ROK f p c′ (R′ f p c′)) →
                ROK (g ∘ f) p c₀ (m >>= λ c′ → R′ f p c′)
      comp-ok g f p c₀ nothing   _  _  = tt
      comp-ok g f p c₀ (just c′) mg rf = res (R′ f p c′) (rf c′)
        where
          res : (n : Maybe _) → ROK f p c′ n → ROK (g ∘ f) p c₀ n
          res nothing   _  = tt
          res (just c″) nf = λ x v df,dg →
            trans (nf x v (proj₁ df,dg)) (mg x (T f (⟦ p ⟧ x) v) (proj₂ df,dg))

      pair-ok : ∀ {C} (f : C ⇒ A) (g : C ⇒ B) (p : X ⇒ C) (c₀ : SCot X (A × B)) →
                (a : Maybe (SCot X C)) → ROK f p (fstᶜ c₀) a →
                (b : Maybe (SCot X C)) → ROK g p (sndᶜ c₀) b →
                ROK ⟨ f , g ⟩ p c₀ (a >>= λ a → b >>= λ b → addᶜ C a b)
      pair-ok f g p c₀ nothing  _  _        _  = tt
      pair-ok f g p c₀ (just a) _  nothing  _  = tt
      pair-ok {C = C} f g p c₀ (just a) ra (just b) rb = res (addᶜ C a b) (add-ok C a b)
        where
          res : (e : Maybe _) → AOK C a b e → ROK ⟨ f , g ⟩ p c₀ e
          res nothing  _  = tt
          res (just e) ae = λ x v (df , dg) →
            trans (ae x v)
            (trans (+-cong (ra x v df) (rb x v dg))
                   (sym (split-ok c₀ x (T f (⟦ p ⟧ x) v) (T g (⟦ p ⟧ x) v))))

    R′-ok : (f : A ⇒ B) (p : X ⇒ A) (c₀ : SCot X B) → ROK f p c₀ (R′ f p c₀)
    R⁺-ok : (f : A ⇒ B) (p : X ⇒ A) (c₀ : SCot X B) → ROK f p c₀ (R⁺ f p c₀)

    R′-ok f p 𝟘          = λ x v _ → refl
    R′-ok f p ⟪ m ⟫      = R⁺-ok f p ⟪ m ⟫
    R′-ok f p (c₁ ,ᶜ c₂) = R⁺-ok f p (c₁ ,ᶜ c₂)

    R⁺-ok id        p c₀ = λ x v _ → refl
    R⁺-ok (g ∘ f)   p c₀ =
      comp-ok g f p c₀ (R′ g (f ∘ p) c₀) (R′-ok g (f ∘ p) c₀) (R′-ok f p)
    R⁺-ok (gen σ)   p c₀ = gen-ok (Zᴳ σ) σ (zgOK σ) p c₀
    R⁺-ok !         p c₀ = λ x v _ → sym (dotᶜ-𝟙 c₀ x)
    R⁺-ok π₁        p c₀ = λ { x (v , w) _ →
      trans (pairᶜ-ok c₀ 𝟘 x v w) (+-identityʳ _) }
    R⁺-ok π₂        p c₀ = λ { x (v , w) _ →
      trans (pairᶜ-ok 𝟘 c₀ x v w) (+-identityˡ _) }
    R⁺-ok ⟨ f , g ⟩ p c₀ =
      pair-ok f g p c₀ (R′ f p (fstᶜ c₀)) (R′-ok f p (fstᶜ c₀))
                       (R′ g p (sndᶜ c₀)) (R′-ok g p (sndᶜ c₀))

    -- The theorem for Rᵒ.
    correctᵒ : (f : A ⇒ B) → OK f (Rᵒ f)
    correctᵒ {A} {B} f = res (R′ f π₁ ⟪ π₂ ⟫) (R′-ok f π₁ ⟪ π₂ ⟫)
      where
        res : (n : Maybe (SCot (A × B) A)) → ROK f π₁ ⟪ π₂ ⟫ n → OK f (n >>= mat)
        res nothing   _  = tt
        res (just c′) rc = res′ (mat c′) (mat-ok c′)
          where
            res′ : (m : Maybe (A × B ⇒ A)) → MOK c′ m → OK f m
            res′ nothing  _  = tt
            res′ (just m) mm = λ x b v df → trans (mm (x , b) v) (rc (x , b) v df)
