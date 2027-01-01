{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Emission of reverse-mode AD over `Σˢ = Full ⊕ Scan`:
--
--   cot f = (tan f) ᵀˢ
--   Rᵉ f  = fromCot A ∘ ev (cot f) ∘ ⟨ π₁ , toCot B ∘ π₂ ⟩
--   gradᵉ one f = Rᵉ f >>= λ Rf → just (Rf ∘ ⟨ id , one ∘ ! ⟩)
------------------------------------------------------------------------

module AD.Scan.Lin.Emit where

open import Data.Maybe.Base using (Maybe; just; _>>=_)

open import Syntax.Ty using (Obj; 𝟙; _×_)
open import AD.Tan using (TanO)
open import Signature.Scan using (Σˢ; embedFull)
open import Syntax.Free Σˢ hiding (Δ)
open import AD.Scan.Lin using (ΛΣˢSig; Λᵀ; tan)
open import AD.Scan.Lin.Eval using (ev; lobj)
import AD.Full.Lin.Emit as FEm
open import Syntax.Lin.Core Σˢ ΛΣˢSig using (Lin)
import Syntax.Lin.Simplify Σˢ ΛΣˢSig as Simp
open Simp.Transposeˢ Λᵀ using (_ᵀˢ)

cot : ∀ {A B} → A ⇒ B → Lin A (TanO B) (TanO A)
cot f = (tan f) ᵀˢ

toCot : ∀ A → A ⇒ lobj (TanO A)
toCot A = embedFull (FEm.toCot A)

fromCot : ∀ A → lobj (TanO A) ⇒ A
fromCot A = embedFull (FEm.fromCot A)

Rᵉ : ∀ {A B} → A ⇒ B → Maybe (A × B ⇒ A)
Rᵉ {A} {B} f =
  ev (cot f) >>= λ e → just (fromCot A ∘ e ∘ ⟨ π₁ , toCot B ∘ π₂ ⟩)

gradᵉ : ∀ {A B} → 𝟙 ⇒ B → A ⇒ B → Maybe (A ⇒ A)
gradᵉ one f = Rᵉ f >>= λ Rf → just (Rf ∘ ⟨ id , one ∘ ! ⟩)
