{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Embedding linear terms along a signature morphism (ADPlan.md,
-- Stage 3b): given a substitution of the primal generators of Σ₁ by
-- programs over Σ₂ (Syntax.Free.Subst) and an injection of the linear
-- generators Λ₁ into Λ₂, every linear term over Σ₁ is one over Σ₂
-- (`embL`: translate each primal argument).  Used to build the linear
-- signature of Signature.Full from those of Body, Cmp, Linalg and Iota.
--
-- Semantics commutes with the embedding (`embL-sem`), given that the
-- primal generators and the linear generators agree: so the adjoint law
-- of an embedded generator is that of the original.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Syntax.Ty using (Ty; Obj)
open import Syntax.Lin.Obj
import Syntax.Free as Fr

module Syntax.Lin.Subst (Σ₁ Σ₂ : Sig)
  (Λ₁ Λ₂ : Obj → LObj Ty → LObj Ty → Set)
  (h : ∀ {A B} → Σ₁ A B → Fr._⇒_ Σ₂ A B)
  (k : ∀ {P X Y} → Λ₁ P X Y → Λ₂ P X Y) where

open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)

import Syntax.Free Σ₁ as F₁
import Syntax.Free Σ₂ as F₂
open import Syntax.Free.Subst Σ₁ Σ₂ using (⟪_⟫)

private
  L₁ L₂ : LinSig
  L₁ = record { Base = Ty ; Λ = Λ₁ }
  L₂ = record { Base = Ty ; Λ = Λ₂ }

import Syntax.Lin.Core Σ₁ L₁ as C₁
import Syntax.Lin.Core Σ₂ L₂ as C₂

private
  variable
    Γ : Obj
    X Y : LObj Ty

embL : C₁.Lin Γ X Y → C₂.Lin Γ X Y
embL C₁.idˡ         = C₂.idˡ
embL (f C₁.∘ˡ g)    = embL f C₂.∘ˡ embL g
embL C₁.0ˡ          = C₂.0ˡ
embL (f C₁.+ˡ g)    = embL f C₂.+ˡ embL g
embL C₁.π₁ˡ         = C₂.π₁ˡ
embL C₁.π₂ˡ         = C₂.π₂ˡ
embL C₁.⟨ f , g ⟩ˡ  = C₂.⟨ embL f , embL g ⟩ˡ
embL C₁.[ f , g ]ˡ  = C₂.[ embL f , embL g ]ˡ
embL (C₁.lgen l p)  = C₂.lgen (k l) (⟪ h ⟫ p)
