{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The forward derivative of scalar bodies (Body = Arith ⊕ Real) as
-- morphisms of Body, for AD.Forward, and its agreement with the
-- semantic forward derivative Tᴳ of AD.Body.Correct, so that
-- AD.Forward.Correct.D-correct applies to every Body morphism.
--
-- On the bundle ((x, x′), (y, y′)) of a binary body, or (x, x′) of a
-- unary one, each generator returns ⟨ primal , tangent ⟩:
--   add  x+y , x′+y′          mul  x·y , x′·y + x·y′        const  c , 0
--   sub  x−y , x′−y′          div  x÷y , x′÷y − (x÷y)·(y′÷y)
--   max  max x y , g·x′ + (y′ − g·y′),  g = [x ≥ y]
--   ge   [x ≥ y] , 0          exp  eˣ , eˣ·x′         log  ln x , x′÷x
--   sqrt √x , x′ ÷ (√x + √x)  sin  sin x , cos x·x′   cos  cos x , 0 − sin x·x′
--   bit operations, uitofp   the primal, and tangent 0
-- (the same formulas as Tᴳ, so each agreement is by definition.)
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Forward.Body {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Maybe.Base using (Maybe; map)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import AD.Body using (R)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)

open import Syntax.Ty
open import Signature.Arith using (S; add; mul; const)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos; xori; shrui; shli; remui; uitofp)
open import Syntax.Free Body hiding (Δ)
import AD.Forward Body Body as Fwd
open import AD.Body.Correct Rs ops s₀ law using (Tᴳ; module M)
import AD.Forward.Correct as FC

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ)
open Signature.Real.Reference Raw ops using (⟦_⟧ᴳ)

private
  -- Coordinates of the bundle of a binary body, and of a unary one.
  x₂ x₂′ y₂ y₂′ : ∀ {s} → (S s × S s) × (S s × S s) ⇒ S s
  x₂  = π₁ ∘ π₁
  x₂′ = π₂ ∘ π₁
  y₂  = π₁ ∘ π₂
  y₂′ = π₂ ∘ π₂

  x₁ x₁′ : ∀ {s} → S s × S s ⇒ S s
  x₁  = π₁
  x₁′ = π₂

  addᴮ mulᴮ : ∀ s {A} → A ⇒ S s → A ⇒ S s → A ⇒ S s
  addᴮ s f g = gen (inj₁ (add s)) ∘ ⟨ f , g ⟩
  mulᴮ s f g = gen (inj₁ (mul s)) ∘ ⟨ f , g ⟩

  zeroᴮ : ∀ s {A} → A ⇒ S s
  zeroᴮ s = gen (inj₁ (const s 0)) ∘ !

Dᴳ : Fwd.Gens
Dᴳ (inj₁ (add s)) = ⟨ addᴮ s x₂ y₂ , addᴮ s x₂′ y₂′ ⟩
Dᴳ (inj₁ (mul s)) = ⟨ mulᴮ s x₂ y₂ , addᴮ s (mulᴮ s x₂′ y₂) (mulᴮ s x₂ y₂′) ⟩
Dᴳ (inj₁ (const s n)) = ⟨ gen (inj₁ (const s n)) , zeroᴮ s ⟩
Dᴳ (inj₂ (sub s {fl})) = ⟨ sub′ x₂ y₂ , sub′ x₂′ y₂′ ⟩
  where sub′ = λ f g → gen (inj₂ (sub s {fl})) ∘ ⟨ f , g ⟩
Dᴳ (inj₂ (div s {fl})) =
  ⟨ div′ x₂ y₂ , gen (inj₂ (sub s {fl})) ∘ ⟨ div′ x₂′ y₂ , mulᴮ s (div′ x₂ y₂) (div′ y₂′ y₂) ⟩ ⟩
  where div′ = λ f g → gen (inj₂ (div s {fl})) ∘ ⟨ f , g ⟩
Dᴳ (inj₂ (max s {fl})) =
  ⟨ gen (inj₂ (max s {fl})) ∘ ⟨ x₂ , y₂ ⟩
  , addᴮ s (mulᴮ s g x₂′) (gen (inj₂ (sub s {fl})) ∘ ⟨ y₂′ , mulᴮ s g y₂′ ⟩) ⟩
  where g = gen (inj₂ (ge s {fl})) ∘ ⟨ x₂ , y₂ ⟩
Dᴳ (inj₂ (ge s {fl})) = ⟨ gen (inj₂ (ge s {fl})) ∘ ⟨ x₂ , y₂ ⟩ , zeroᴮ s ⟩
Dᴳ (inj₂ (exp s {fl})) = ⟨ e , mulᴮ s e x₁′ ⟩
  where e = gen (inj₂ (exp s {fl})) ∘ x₁
Dᴳ (inj₂ (log s {fl})) = ⟨ gen (inj₂ (log s {fl})) ∘ x₁ , gen (inj₂ (div s {fl})) ∘ ⟨ x₁′ , x₁ ⟩ ⟩
Dᴳ (inj₂ (sqrt s {fl})) =
  ⟨ r , gen (inj₂ (div s {fl})) ∘ ⟨ x₁′ , addᴮ s r r ⟩ ⟩
  where r = gen (inj₂ (sqrt s {fl})) ∘ x₁
Dᴳ (inj₂ (sin s {fl})) = ⟨ gen (inj₂ (sin s {fl})) ∘ x₁ , mulᴮ s (gen (inj₂ (cos s {fl})) ∘ x₁) x₁′ ⟩
Dᴳ (inj₂ (cos s {fl})) =
  ⟨ gen (inj₂ (cos s {fl})) ∘ x₁
  , gen (inj₂ (sub s {fl})) ∘ ⟨ zeroᴮ s , mulᴮ s (gen (inj₂ (sin s {fl})) ∘ x₁) x₁′ ⟩ ⟩
Dᴳ (inj₂ (xori s {w}))  = ⟨ gen (inj₂ (xori s {w})) ∘ ⟨ x₂ , y₂ ⟩ , zeroᴮ s ⟩
Dᴳ (inj₂ (shrui s {w})) = ⟨ gen (inj₂ (shrui s {w})) ∘ ⟨ x₂ , y₂ ⟩ , zeroᴮ s ⟩
Dᴳ (inj₂ (shli s {w}))  = ⟨ gen (inj₂ (shli s {w})) ∘ ⟨ x₂ , y₂ ⟩ , zeroᴮ s ⟩
Dᴳ (inj₂ (remui s {w})) = ⟨ gen (inj₂ (remui s {w})) ∘ ⟨ x₂ , y₂ ⟩ , zeroᴮ s ⟩
Dᴳ (inj₂ (uitofp s t {w})) = ⟨ gen (inj₂ (uitofp s t {w})) ∘ x₁ , zeroᴮ t ⟩

open FC.Model ⟦_⟧ᵀ ⟦_⟧ᴳ Tᴳ Dᴳ public using (zip) renaming (⟦_⟧ to ⟦_⟧ˢ)

-- Each generator's derivative term agrees with Tᴳ.
Dᴳ-ok : ∀ {A B} (σ : Body A B) x v →
        ⟦ Dᴳ σ ⟧ˢ (zip A x v) ≡ zip B (⟦ σ ⟧ᴳ x) (Tᴳ σ x v)
Dᴳ-ok (inj₁ (add s))      (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (mul s))      (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (const s n))  x       v       = refl
Dᴳ-ok (inj₂ (sub s))      (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (div s))      (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (max s))      (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (ge s))       (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (exp s))      x       v       = refl
Dᴳ-ok (inj₂ (log s))      x       v       = refl
Dᴳ-ok (inj₂ (sqrt s))     x       v       = refl
Dᴳ-ok (inj₂ (sin s))      x       v       = refl
Dᴳ-ok (inj₂ (cos s))      x       v       = refl
Dᴳ-ok (inj₂ (xori s))     (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (shrui s))    (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (shli s))     (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (remui s))    (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (uitofp s t)) x       v       = refl

-- The functor on bodies.
bodyD : ∀ {A B} → A ⇒ B → Fwd.Bun A ⇒ Fwd.Bun B
bodyD = Fwd.Derivative.D Dᴳ

-- Hence D computes the forward derivative of every body.
open FC.Model ⟦_⟧ᵀ ⟦_⟧ᴳ Tᴳ Dᴳ public using (T; module Proof)
open Proof Dᴳ-ok public using (D-correct)

-- D is a morphism of Body again, so it iterates: D (D f) is the second
-- derivative, and D-correct applies to D f like to any morphism.
D² : ∀ {A B} → A ⇒ B → Fwd.Bun (Fwd.Bun A) ⇒ Fwd.Bun (Fwd.Bun B)
D² f = Fwd.Derivative.D Dᴳ (Fwd.Derivative.D Dᴳ f)

D²-correct : ∀ {A B} (f : A ⇒ B) x v w →
             ⟦ D² f ⟧ˢ (zip (Fwd.Bun A) (zip A x v) w)
             ≡ zip (Fwd.Bun B) (⟦ Fwd.Derivative.D Dᴳ f ⟧ˢ (zip A x v)) (T {Fwd.Bun A} {Fwd.Bun B} (Fwd.Derivative.D Dᴳ f) (zip A x v) w)
D²-correct {A} {B} f x v w = D-correct {Fwd.Bun A} {Fwd.Bun B} (Fwd.Derivative.D Dᴳ f) (zip A x v) w

-- The T of AD.Forward.Correct is the forward derivative the reverse
-- mode is proved against (AD.Reverse.Correct, via AD.Body.Correct).
T≡ : ∀ {A B} (f : A ⇒ B) x v → M.T f x v ≡ T f x v
T≡ id          x v = refl
T≡ (g ∘ f)     x v = trans (cong (λ u → M.T g (⟦ f ⟧ˢ x) u) (T≡ f x v)) (T≡ g _ _)
T≡ (gen σ)     x v = refl
T≡ !           x v = refl
T≡ π₁          x v = refl
T≡ π₂          x v = refl
T≡ ⟨ f , g ⟩   x v = cong₂ _,_ (T≡ f x v) (T≡ g x v)

-- Forward over reverse: the derivative of the reverse derivative (a
-- Hessian-vector product, when the output cotangent is held fixed).
-- Both are morphisms of Body, so this is just their composition.
fwd-over-rev : ∀ {A B} → A ⇒ B → Maybe (Fwd.Bun (A × B) ⇒ Fwd.Bun A)
fwd-over-rev f = map (Fwd.Derivative.D Dᴳ) (R f)
