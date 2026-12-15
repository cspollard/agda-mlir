{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The linear part of D⃗ (ADPlan.md, Stage 2), for any primal signature Σ
-- and linear generators Λ over the types: given the linear derivative
-- Dᴸ σ of each generator, `tan f` is that of every morphism, by
-- recursion on the syntax (the unique cartesian extension of Dᴸ; the
-- first component of D⃗ f is f, AD.Lin.Forward).  Instances: AD.Body.Lin
-- and AD.Linalg.Lin.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Ty using (Ty; Obj)
open import Syntax.Lin.Obj using (LObj; LinSig)

module AD.Lin.Tangent {Σ : Sig} (Λ : Obj → LObj Ty → LObj Ty → Set) where

open import Syntax.Free Σ as F hiding (Δ)
open import AD.Tan using (TanO)

LS : LinSig
LS = record { Base = Ty ; Λ = Λ }

open import Syntax.Lin.Core Σ LS

module Extend (Dᴸ : ∀ {A B} → Σ A B → Lin A (TanO A) (TanO B)) where

  tan : ∀ {A B} → A ⇒ B → Lin A (TanO A) (TanO B)
  tan id          = idˡ
  tan (g ∘ f)     = reindex f (tan g) ∘ˡ tan f
  tan (gen σ)     = Dᴸ σ
  tan !           = 0ˡ
  tan π₁          = π₁ˡ
  tan π₂          = π₂ˡ
  tan ⟨ f , g ⟩   = ⟨ tan f , tan g ⟩ˡ
