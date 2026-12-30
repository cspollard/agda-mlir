{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The forward derivative of scalar bodies (Body = Arith ⊕ Real) as
-- morphisms of Body, for AD.Forward, and its agreement with the
-- semantic forward derivative Tᴳ of AD.Body.Semantics, so that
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
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)

open import Syntax.Ty
open import Signature.Arith using (S; add; mul; const)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos; tanh; log1p; expm1; absf; erf; floor; ceil; powf; atan2; xori; shrui; shli; remui; uitofp; select)
open import Syntax.Free Body hiding (Δ)
import AD.Forward Body Body as Fwd
open import AD.Body.Semantics Rs ops s₀ law using (Tᴳ; module M)
import AD.Forward.Correct as FC

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ)
open Signature.Real.Reference Raw ops using (⟦_⟧ᴳ)

open import AD.Forward.Body.Syntax public using (Dᴳ; bodyD)

open FC.Model ⟦_⟧ᵀ ⟦_⟧ᴳ Tᴳ Dᴳ public using (zip) renaming (⟦_⟧ to ⟦_⟧ˢ)

-- Each generator's derivative term agrees with Tᴳ.
Dᴳ-ok : ∀ {A B} (σ : Body A B) x v →
        ⟦ Dᴳ σ ⟧ˢ (zip A x v) ≡ zip B (⟦ σ ⟧ᴳ x) (Tᴳ σ x v)
Dᴳ-ok (inj₁ (add f32))   (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (add f64))   (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (add i1))    (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (add i32))   (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (add i64))   (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (add index)) (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (mul f32))   (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (mul f64))   (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (mul i1))    (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (mul i32))   (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (mul i64))   (x , y) (v , w) = refl
Dᴳ-ok (inj₁ (mul index)) (x , y) (v , w) = refl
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
Dᴳ-ok (inj₂ (tanh s))     x       v       = refl
Dᴳ-ok (inj₂ (log1p s))    x       v       = refl
Dᴳ-ok (inj₂ (expm1 s))    x       v       = refl
Dᴳ-ok (inj₂ (absf s))     x       v       = refl
Dᴳ-ok (inj₂ (erf s))      x       v       = refl
Dᴳ-ok (inj₂ (floor s))    x       v       = refl
Dᴳ-ok (inj₂ (ceil s))     x       v       = refl
Dᴳ-ok (inj₂ (powf s))     (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (atan2 s))    (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (xori s))     (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (shrui s))    (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (shli s))     (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (remui s))    (x , y) (v , w) = refl
Dᴳ-ok (inj₂ (uitofp s t)) x       v       = refl
Dᴳ-ok (inj₂ (select s))   (c , (x , y)) (u , (v , w)) = refl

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

-- The T of AD.Forward.Correct is the specification's forward
-- derivative (AD.Model, via AD.Body.Semantics).
T≡ : ∀ {A B} (f : A ⇒ B) x v → M.T f x v ≡ T f x v
T≡ id          x v = refl
T≡ (g ∘ f)     x v = trans (cong (λ u → M.T g (⟦ f ⟧ˢ x) u) (T≡ f x v)) (T≡ g _ _)
T≡ (gen σ)     x v = refl
T≡ !           x v = refl
T≡ π₁          x v = refl
T≡ π₂          x v = refl
T≡ ⟨ f , g ⟩   x v = cong₂ _,_ (T≡ f x v) (T≡ g x v)

