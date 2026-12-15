{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The forward derivative of scalar bodies (Body = Arith ⊕ Real) as
-- morphisms of Body: the syntactic part of AD.Forward.Body, with no
-- semantic parameters, so that D can be emitted as code
-- (Testing.Forward).  AD.Forward.Body proves it correct.
--
-- On the bundle ((x, x′), (y, y′)) of a binary body, or (x, x′) of a
-- unary one, each generator returns ⟨ primal , tangent ⟩:
--   add  x+y , x′+y′          mul  x·y , x′·y + x·y′        const  c , 0
--   sub  x−y , x′−y′          div  x÷y , x′÷y − (x÷y)·(y′÷y)
--   max  max x y , g·x′ + (y′ − g·y′),  g = [x ≥ y]
--   ge   [x ≥ y] , 0          exp  eˣ , eˣ·x′         log  ln x , x′÷x
--   sqrt √x , x′ ÷ (√x + √x)  sin  sin x , cos x·x′   cos  cos x , 0 − sin x·x′
--   bit operations, uitofp   the primal, and tangent 0
------------------------------------------------------------------------

module AD.Forward.Body.Syntax where

open import Data.Maybe.Base using (Maybe; map)
open import Data.Sum.Base using (inj₁; inj₂)
open import AD.Body using (R)

open import Syntax.Ty
open import Signature.Arith using (S; add; mul; const)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos; xori; shrui; shli; remui; uitofp)
open import Syntax.Free Body hiding (Δ)
import AD.Forward Body Body as Fwd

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

  -- The tangents of add and mul: the formulas at a float type, the
  -- literal 0 at an integer type (whose tangent is zero: AD.Tan), so
  -- that integer index arithmetic carries no tangent code.
  addT mulT : ∀ s → (S s × S s) × (S s × S s) ⇒ S s
  addT f32    = addᴮ f32 x₂′ y₂′
  addT f64    = addᴮ f64 x₂′ y₂′
  addT s      = zeroᴮ s
  mulT f32    = addᴮ f32 (mulᴮ f32 x₂′ y₂) (mulᴮ f32 x₂ y₂′)
  mulT f64    = addᴮ f64 (mulᴮ f64 x₂′ y₂) (mulᴮ f64 x₂ y₂′)
  mulT s      = zeroᴮ s

Dᴳ : Fwd.Gens
Dᴳ (inj₁ (add s)) = ⟨ addᴮ s x₂ y₂ , addT s ⟩
Dᴳ (inj₁ (mul s)) = ⟨ mulᴮ s x₂ y₂ , mulT s ⟩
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

-- The functor on bodies.
bodyD : ∀ {A B} → A ⇒ B → Fwd.Bun A ⇒ Fwd.Bun B
bodyD = Fwd.Derivative.D Dᴳ

-- Forward over reverse: the derivative of the reverse derivative (a
-- Hessian-vector product, when the output cotangent is held fixed).
-- Both are morphisms of Body, so this is just their composition.
fwd-over-rev : ∀ {A B} → A ⇒ B → Maybe (Fwd.Bun (A × B) ⇒ Fwd.Bun A)
fwd-over-rev f = map (Fwd.Derivative.D Dᴳ) (R f)
