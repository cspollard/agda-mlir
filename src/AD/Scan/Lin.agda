{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The linear signature of `Σˢ = Full ⊕ Scan` (PLAN.md §4.1):
-- embeds `AD.Full.Lin` via `Syntax.Lin.Subst` and adds the forward
-- and reverse scan linear generators `lscanFwd` and `lscanRev`
-- (mutually transposes of each other).
------------------------------------------------------------------------

module AD.Scan.Lin where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import Syntax.Ty using (Ty; Obj; _×_)
open import Syntax.Lin.Obj using (LObj; LinSig)
open import AD.Tan using (TanO)
open import Signature.Full using (Σ)
open import Signature.Scan using (Scan; scan; scanRev; Σˢ; Tape; embedFull)
import Syntax.Free Σ as F
import Syntax.Free Σˢ as FS
import AD.Full.Lin as FL

------------------------------------------------------------------------
-- Linear generators for Scan

data ΛS : Obj → LObj Ty → LObj Ty → Set where
  lscanFwd : (n : ℕ) {Q X S : Obj} (step : Q × (X × S) F.⇒ S) →
             ΛS (Q × (Tape n X × S)) (TanO (Q × (Tape n X × S))) (TanO (Tape (suc n) S))
  lscanRev : (n : ℕ) {Q X S : Obj} (step : Q × (X × S) F.⇒ S) →
             ΛS (Q × (Tape n X × S)) (TanO (Tape (suc n) S)) (TanO (Q × (Tape n X × S)))

ΛΣˢ : Obj → LObj Ty → LObj Ty → Set
ΛΣˢ P X Y = FL.ΛF P X Y ⊎ ΛS P X Y

ΛΣˢSig : LinSig
ΛΣˢSig = record { Base = Ty ; Λ = ΛΣˢ }

open import Syntax.Lin.Core Σˢ ΛΣˢSig

-- Embedding of `AD.Full.Lin` into `AD.Scan.Lin`.
module Emb where
  hF : ∀ {A B} → Σ A B → A FS.⇒ B
  hF g = FS.gen (inj₁ g)

  kF : ∀ {P X Y} → FL.ΛF P X Y → ΛΣˢ P X Y
  kF l = inj₁ l

open Emb public
open import Syntax.Lin.Subst Σ Σˢ FL.ΛF ΛΣˢ hF kF using () renaming (embL to embF)

------------------------------------------------------------------------
-- Linear derivatives and transposes

Dᴸ : ∀ {A B} → Σˢ A B → Lin A (TanO A) (TanO B)
Dᴸ (inj₁ g)              = embF (FL.Dᴸ g)
Dᴸ (inj₂ (scan n step))  = lgen (inj₂ (lscanFwd n step)) FS.id
Dᴸ (inj₂ (scanRev n r))  = 0ˡ

Λᵀ : ∀ {P X Y} → ΛΣˢ P X Y → Lin P Y X
Λᵀ (inj₁ l)                   = embF (FL.Λᵀ l)
Λᵀ (inj₂ (lscanFwd n step))   = lgen (inj₂ (lscanRev n step)) FS.id
Λᵀ (inj₂ (lscanRev n step))   = lgen (inj₂ (lscanFwd n step)) FS.id

import AD.Lin.Tangent {Σˢ} ΛΣˢ as T
open T.Extend Dᴸ public using (tan)
