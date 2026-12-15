{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The linear signature of scalar bodies (ADPlan.md, Stage 2): the
-- linear maps that the derivatives of the Body generators are built
-- from, each reading at most one primal scalar.
--
--   mulL s : P ↦ (v ↦ P · v)        mulR s : P ↦ (v ↦ v · P)
--   divR s : P ↦ (v ↦ v ÷ P)        negl s : (v ↦ 0 − v)
--
-- negl s : (v ↦ 0 − v)      subl s : (v , w) ↦ v − w
-- Each of mulL, mulR, divR, negl is its own transpose; the transpose
-- of subl is ⟨ id , negl ⟩.  subl is a generator (not [ id , negl ])
-- so that its evaluation is the primal `sub`, as in the bundle
-- functor D; as a result (Λᵀ subl)ᵀ is not ≈ˡ to subl, and the
-- involution `ᵀᵀ` is not claimed for Body.  The transpose theorem
-- and the functoriality of ᵀ do not need it.
------------------------------------------------------------------------

module AD.Body.Lin where

open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty
open import Syntax.Lin.Obj
open import Signature.Arith using (S; isFloat)
open import Signature.Real using (Body)

data ΛB : Obj → LObj Ty → LObj Ty → Set where
  mulL mulR : ∀ s → ΛB (S s) ⌈ scalar s ⌉ ⌈ scalar s ⌉
  divR      : ∀ s .{fl : True (isFloat s)} → ΛB (S s) ⌈ scalar s ⌉ ⌈ scalar s ⌉
  negl      : ∀ s .{fl : True (isFloat s)} → ΛB 𝟙 ⌈ scalar s ⌉ ⌈ scalar s ⌉
  subl      : ∀ s .{fl : True (isFloat s)} → ΛB 𝟙 (⌈ scalar s ⌉ ⊕ ⌈ scalar s ⌉) ⌈ scalar s ⌉

ΛBSig : LinSig
ΛBSig = record { Base = Ty ; Λ = ΛB }

open import Syntax.Free Body using (id)
open import Syntax.Lin.Core Body ΛBSig

-- The transpose of each generator.
Λᵀ : ∀ {P X Y} → ΛB P X Y → Lin P Y X
Λᵀ (mulL s)       = lgen (mulL s) id
Λᵀ (mulR s)       = lgen (mulR s) id
Λᵀ (divR s {fl})  = lgen (divR s {fl}) id
Λᵀ (negl s {fl})  = lgen (negl s {fl}) id
Λᵀ (subl s {fl})  = ⟨ idˡ , lgen (negl s {fl}) id ⟩ˡ
