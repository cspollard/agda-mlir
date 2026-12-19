{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The emission E^op of reverse mode (ADPlan.md, Stage 3b.4): the
-- reverse derivative of f : A ⇒ B as a program A × B ⇒ A, from the
-- cotangent term `cot f = (tan f) ᵀˢ` (the transpose of the linear part
-- of D⃗, without zeros) and `ev` (AD.Full.Lin.Eval):
--
--   Rᵉ f = fromCot ∘ ev (cot f) ∘ ⟨ π₁ , toCot ∘ π₂ ⟩
--
-- `ev` speaks of tangent objects (`lobj (TanO A)`: an integer type has
-- the terminal object), the reverse derivative of the types
-- themselves, so the cotangent is dropped at integer types on the way
-- in (`toCot`) and the integer components of the result are the literal
-- 0 (`fromCot`).  `Rᵉ f` is `nothing`
-- exactly when `cot f` mentions `lscatterIx` (a data-dependent gather).
-- It replaced the hand-written reverse mode `Rᵒ` (same type; deleted
-- 2026-12-19, ADPlan.md 3b.5); `gradᵉ` is `AD.Select.grad`.
--
-- That `ev (cot f)` is adjoint to T f is AD.Full.Lin.Cotangent.
------------------------------------------------------------------------

module AD.Full.Lin.Emit where

open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)

open import Syntax.Ty
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉)
open import AD.Tan using (TanSig; TanO)
open import Signature.Full using (Σ)
open import Syntax.Free Σ hiding (Δ)
open import AD.Full.Lin using (ΛFSig; Λᵀ; tan)
open import AD.Full.Lin.Eval using (ev; lobj; zeroT)
open import Syntax.Lin.Core Σ ΛFSig using (Lin)
import Syntax.Lin.Simplify Σ ΛFSig as Simp
open Simp.Transposeˢ Λᵀ using (_ᵀˢ)

-- The cotangent program: the transpose of the tangent, without zeros.
cot : ∀ {A B} → A ⇒ B → Lin A (TanO B) (TanO A)
cot f = (tan f) ᵀˢ

------------------------------------------------------------------------
-- Between a type and its cotangent object, by cases on the scalar type

toCotS : ∀ s t → ‵ t ⇒ lobj (TanSig s t)
toCotS f32   t = id
toCotS f64   t = id
toCotS i1    t = !
toCotS i32   t = !
toCotS i64   t = !
toCotS index t = !

fromCotS : ∀ s t → lobj (TanSig s t) ⇒ ‵ t
fromCotS f32   t = id
fromCotS f64   t = id
fromCotS i1    t = zeroT t ∘ !
fromCotS i32   t = zeroT t ∘ !
fromCotS i64   t = zeroT t ∘ !
fromCotS index t = zeroT t ∘ !

toCotT : ∀ t → ‵ t ⇒ lobj (TanO (‵ t))
toCotT (scalar s)   = toCotS s (scalar s)
toCotT (tensor Z s) = toCotS s (tensor Z s)

fromCotT : ∀ t → lobj (TanO (‵ t)) ⇒ ‵ t
fromCotT (scalar s)   = fromCotS s (scalar s)
fromCotT (tensor Z s) = fromCotS s (tensor Z s)

toCot : ∀ A → A ⇒ lobj (TanO A)
toCot 𝟙       = id
toCot (‵ t)   = toCotT t
toCot (A × B) = ⟨ toCot A ∘ π₁ , toCot B ∘ π₂ ⟩

fromCot : ∀ A → lobj (TanO A) ⇒ A
fromCot 𝟙       = id
fromCot (‵ t)   = fromCotT t
fromCot (A × B) = ⟨ fromCot A ∘ π₁ , fromCot B ∘ π₂ ⟩

------------------------------------------------------------------------
-- The emission

Rᵉ : ∀ {A B} → A ⇒ B → Maybe (A × B ⇒ A)
Rᵉ {A} {B} f =
  ev (cot f) >>= λ e → just (fromCot A ∘ e ∘ ⟨ π₁ , toCot B ∘ π₂ ⟩)

-- The gradient of a map: seed the output cotangent.
gradᵉ : ∀ {A B} → 𝟙 ⇒ B → A ⇒ B → Maybe (A ⇒ A)
gradᵉ one f = Rᵉ f >>= λ Rf → just (Rf ∘ ⟨ id , one ∘ ! ⟩)
