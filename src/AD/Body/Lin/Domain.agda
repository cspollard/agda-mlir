{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The domain of the linear part of forward mode, for scalar bodies
-- (ADPlan.md §0, finish line step 1a): wherever a body is defined, so
-- is its linear derivative,
--
--   Def-tan : M.Def f x → DefL (tan f) x
--
-- M.Def (AD.Body.Semantics) is the domain of the specification (div
-- needs y # 0, log and sqrt need 0 < x); DefL (AD.Body.Lin.Adjoint) is
-- the domain the transpose theorem asks for (divR needs its divisor
-- apart from 0).  The two differ at log and sqrt, whose linear parts
-- divide by x and by √x + √x: 0 < x gives x # 0, and 0 < √x
-- (Semantics.Lawful.0<√) gives √x + √x # 0.  Every other generator's
-- linear part has no division, or divides by y where div's Def asks
-- y # 0.  Composition is reindexing (Syntax.Lin.Model.reindex-Def).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; 0<√)

module AD.Body.Lin.Domain {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Syntax.Ty
open import Syntax.DecEq using (_≟ˢ_)
open import Signature.Arith using (add; mul; const)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos; tanh; log1p; expm1; absf; erf; floor; ceil; powf; atan2; xori; shrui; shli; remui; uitofp; select)
open import Syntax.Free Body using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)
open import AD.Body.Lin.Tangent using (Dᴸ; tan)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (Car)
open import AD.Body.Semantics Rs ops s₀ law using (DefS; Defᴳ; module M)
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (module Sem)
open Signature.Real.Reference Raw ops using (⟦_⟧ₒ)

private
  module O = RealOps ops
  module S s = Semiring (Rs s)
  open LawfulReal law using (_#_; _<_; field′; isOrderedHeytingField)
  open import Data.Real.Abstract.Field.Properties isOrderedHeytingField using (0<+0<; 0<⇒#0)

------------------------------------------------------------------------
-- log and sqrt: positivity gives the divisor apart from 0

logD : ∀ s (e : Dec (s ≡ s₀)) (x : Car s) →
       DefS s e (λ x → S.0# s₀ < x) x → DefS s e (λ y → y # S.0# s₀) x
logD s (yes refl) x d = 0<⇒#0 d
logD s (no _)     x d = tt

sqrtD : ∀ s (e : Dec (s ≡ s₀)) (x : Car s) →
        DefS s e (λ x → S.0# s₀ < x) x →
        DefS s e (λ y → y # S.0# s₀) (S._+_ s (O.√ s x) (O.√ s x))
sqrtD s (yes refl) x d = 0<⇒#0 (0<+0< (0<√ law d) (0<√ law d))
sqrtD s (no _)     x d = tt

------------------------------------------------------------------------
-- The generators

Defᴳ-tan : ∀ {A B} (σ : Body A B) (x : ⟦ A ⟧ₒ) → Defᴳ σ x → Sem.DefL (Dᴸ σ) x
Defᴳ-tan (inj₁ (add s))     x d = tt , tt
Defᴳ-tan (inj₁ (mul f32))   x d = (tt , tt) , (tt , tt)
Defᴳ-tan (inj₁ (mul f64))   x d = (tt , tt) , (tt , tt)
Defᴳ-tan (inj₁ (mul i1))    x d = tt
Defᴳ-tan (inj₁ (mul i32))   x d = tt
Defᴳ-tan (inj₁ (mul i64))   x d = tt
Defᴳ-tan (inj₁ (mul index)) x d = tt
Defᴳ-tan (inj₁ (const s n)) x d = tt
Defᴳ-tan (inj₂ (sub f32))   x d = tt
Defᴳ-tan (inj₂ (sub f64))   x d = tt
Defᴳ-tan (inj₂ (sub i1 {()}))    x d
Defᴳ-tan (inj₂ (sub i32 {()}))   x d
Defᴳ-tan (inj₂ (sub i64 {()}))   x d
Defᴳ-tan (inj₂ (sub index {()})) x d
Defᴳ-tan (inj₂ (div f32))   (x , y) d = ((tt , d) , ((tt , d) , tt)) , tt
Defᴳ-tan (inj₂ (div f64))   (x , y) d = ((tt , d) , ((tt , d) , tt)) , tt
Defᴳ-tan (inj₂ (div i1 {()}))    x d
Defᴳ-tan (inj₂ (div i32 {()}))   x d
Defᴳ-tan (inj₂ (div i64 {()}))   x d
Defᴳ-tan (inj₂ (div index {()})) x d
Defᴳ-tan (inj₂ (max f32))   x d = (tt , tt) , ((tt , (tt , tt)) , tt)
Defᴳ-tan (inj₂ (max f64))   x d = (tt , tt) , ((tt , (tt , tt)) , tt)
Defᴳ-tan (inj₂ (max i1 {()}))    x d
Defᴳ-tan (inj₂ (max i32 {()}))   x d
Defᴳ-tan (inj₂ (max i64 {()}))   x d
Defᴳ-tan (inj₂ (max index {()})) x d
Defᴳ-tan (inj₂ (ge s))      x d = tt
Defᴳ-tan (inj₂ (exp f32))   x d = tt
Defᴳ-tan (inj₂ (exp f64))   x d = tt
Defᴳ-tan (inj₂ (exp i1 {()}))    x d
Defᴳ-tan (inj₂ (exp i32 {()}))   x d
Defᴳ-tan (inj₂ (exp i64 {()}))   x d
Defᴳ-tan (inj₂ (exp index {()})) x d
Defᴳ-tan (inj₂ (log f32))   x d = logD f32 (f32 ≟ˢ s₀) x d
Defᴳ-tan (inj₂ (log f64))   x d = logD f64 (f64 ≟ˢ s₀) x d
Defᴳ-tan (inj₂ (log i1 {()}))    x d
Defᴳ-tan (inj₂ (log i32 {()}))   x d
Defᴳ-tan (inj₂ (log i64 {()}))   x d
Defᴳ-tan (inj₂ (log index {()})) x d
Defᴳ-tan (inj₂ (sqrt f32))  x d = sqrtD f32 (f32 ≟ˢ s₀) x d
Defᴳ-tan (inj₂ (sqrt f64))  x d = sqrtD f64 (f64 ≟ˢ s₀) x d
Defᴳ-tan (inj₂ (sqrt i1 {()}))    x d
Defᴳ-tan (inj₂ (sqrt i32 {()}))   x d
Defᴳ-tan (inj₂ (sqrt i64 {()}))   x d
Defᴳ-tan (inj₂ (sqrt index {()})) x d
Defᴳ-tan (inj₂ (sin f32))   x d = tt
Defᴳ-tan (inj₂ (sin f64))   x d = tt
Defᴳ-tan (inj₂ (sin i1 {()}))    x d
Defᴳ-tan (inj₂ (sin i32 {()}))   x d
Defᴳ-tan (inj₂ (sin i64 {()}))   x d
Defᴳ-tan (inj₂ (sin index {()})) x d
Defᴳ-tan (inj₂ (cos f32))   x d = tt , tt
Defᴳ-tan (inj₂ (cos f64))   x d = tt , tt
Defᴳ-tan (inj₂ (cos i1 {()}))    x d
Defᴳ-tan (inj₂ (cos i32 {()}))   x d
Defᴳ-tan (inj₂ (cos i64 {()}))   x d
Defᴳ-tan (inj₂ (cos index {()})) x d
Defᴳ-tan (inj₂ (tanh f32))  x d = tt
Defᴳ-tan (inj₂ (tanh f64))  x d = tt
Defᴳ-tan (inj₂ (tanh i1 {()}))    x d
Defᴳ-tan (inj₂ (tanh i32 {()}))   x d
Defᴳ-tan (inj₂ (tanh i64 {()}))   x d
Defᴳ-tan (inj₂ (tanh index {()})) x d
Defᴳ-tan (inj₂ (log1p f32)) x d = d
Defᴳ-tan (inj₂ (log1p f64)) x d = d
Defᴳ-tan (inj₂ (log1p i1 {()}))    x d
Defᴳ-tan (inj₂ (log1p i32 {()}))   x d
Defᴳ-tan (inj₂ (log1p i64 {()}))   x d
Defᴳ-tan (inj₂ (log1p index {()})) x d
Defᴳ-tan (inj₂ (expm1 f32)) x d = tt
Defᴳ-tan (inj₂ (expm1 f64)) x d = tt
Defᴳ-tan (inj₂ (expm1 i1 {()}))    x d
Defᴳ-tan (inj₂ (expm1 i32 {()}))   x d
Defᴳ-tan (inj₂ (expm1 i64 {()}))   x d
Defᴳ-tan (inj₂ (expm1 index {()})) x d
Defᴳ-tan (inj₂ (absf f32))  x d = tt
Defᴳ-tan (inj₂ (absf f64))  x d = tt
Defᴳ-tan (inj₂ (absf i1 {()}))    x d
Defᴳ-tan (inj₂ (absf i32 {()}))   x d
Defᴳ-tan (inj₂ (absf i64 {()}))   x d
Defᴳ-tan (inj₂ (absf index {()})) x d
Defᴳ-tan (inj₂ (erf f32))   x d = tt
Defᴳ-tan (inj₂ (erf f64))   x d = tt
Defᴳ-tan (inj₂ (erf i1 {()}))    x d
Defᴳ-tan (inj₂ (erf i32 {()}))   x d
Defᴳ-tan (inj₂ (erf i64 {()}))   x d
Defᴳ-tan (inj₂ (erf index {()})) x d
Defᴳ-tan (inj₂ (floor s))   x d = tt
Defᴳ-tan (inj₂ (ceil s))    x d = tt
Defᴳ-tan (inj₂ (powf f32))  (x , y) d = ((tt , tt) , logD f32 (f32 ≟ˢ s₀) x d) , (tt , tt)
Defᴳ-tan (inj₂ (powf f64))  (x , y) d = ((tt , tt) , logD f64 (f64 ≟ˢ s₀) x d) , (tt , tt)
Defᴳ-tan (inj₂ (powf i1 {()}))    x d
Defᴳ-tan (inj₂ (powf i32 {()}))   x d
Defᴳ-tan (inj₂ (powf i64 {()}))   x d
Defᴳ-tan (inj₂ (powf index {()})) x d
Defᴳ-tan (inj₂ (atan2 f32)) (y , x) d = (((tt , tt) , (tt , tt)) , tt) , d
Defᴳ-tan (inj₂ (atan2 f64)) (y , x) d = (((tt , tt) , (tt , tt)) , tt) , d
Defᴳ-tan (inj₂ (atan2 i1 {()}))    x d
Defᴳ-tan (inj₂ (atan2 i32 {()}))   x d
Defᴳ-tan (inj₂ (atan2 i64 {()}))   x d
Defᴳ-tan (inj₂ (atan2 index {()})) x d
Defᴳ-tan (inj₂ (xori s))    x d = tt
Defᴳ-tan (inj₂ (shrui s))   x d = tt
Defᴳ-tan (inj₂ (shli s))    x d = tt
Defᴳ-tan (inj₂ (remui s))   x d = tt
Defᴳ-tan (inj₂ (uitofp s t)) x d = tt
Defᴳ-tan (inj₂ (select f32))  x d = _
Defᴳ-tan (inj₂ (select f64))  x d = _
Defᴳ-tan (inj₂ (select i1 {()}))    x d
Defᴳ-tan (inj₂ (select i32 {()}))   x d
Defᴳ-tan (inj₂ (select i64 {()}))   x d
Defᴳ-tan (inj₂ (select index {()})) x d

------------------------------------------------------------------------
-- Every body

Def-tan : ∀ {A B} (f : A ⇒ B) (x : ⟦ A ⟧ₒ) → M.Def f x → Sem.DefL (tan f) x
Def-tan id          x d         = tt
Def-tan (g ∘ f)     x (df , dg) =
  Def-tan f x df , Sem.reindex-Def f (tan g) x (Def-tan g _ dg)
Def-tan (gen σ)     x d         = Defᴳ-tan σ x d
Def-tan !           x d         = tt
Def-tan π₁          x d         = tt
Def-tan π₂          x d         = tt
Def-tan ⟨ f , g ⟩   x (df , dg) = Def-tan f x df , Def-tan g x dg
