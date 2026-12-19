{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The linear signature of Signature.Full (ADPlan.md, Stage 3b.1): the
-- linear maps that the derivatives of every generator of
--
--   Σ = (Body ⊕ Cmp) ⊕ (Linalg ⊕ Iota)
--
-- are built from, with `Dᴸ` (the linear derivative of each generator),
-- and `Λᵀ` (the transpose of each linear generator).  The Body and
-- Linalg parts are those of AD.Body.Lin and AD.Linalg.Lin, embedded
-- (Syntax.Lin.Subst); new here:
--
--   comparisons   lt: derivative 0
--   casts         a cast between floats casts the tangent: lext (f32 to
--                 f64) and ltrunc (f64 to f32), transposes of each
--                 other; every other cast has derivative 0 (an integer
--                 type has the zero tangent)
--   iota, uitofpᵀ, scalarᵀ    derivative 0
--   gather        lgatherIx: the same gather of the tangent of the
--                 data, through the (primal) index tensor, whose own
--                 tangent is the zero object; and its transpose
--                 lscatterIx, a scatter-add through the index.  It has
--                 no primal counterpart in Full, so the emitted reverse
--                 mode reports none (AD.Full.Lin.Eval).
------------------------------------------------------------------------

module AD.Full.Lin where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import Syntax.Ty
open import Syntax.Lin.Obj
open import AD.Tan using (TanO)
open import Signature.Arith using (S; isWord)
open import Signature.Real using (Body)
open import Signature.Cmp using (Cmp; lt; cast)
open import Signature.Linalg using (Linalg; Tsr)
open import Signature.Iota using (Iota; iota; uitofpᵀ; scalarᵀ; gather)
open import Signature.Full using (Σ)
open import Linear.Index using (Prod; ι; _⊗_)
import Syntax.Free Σ as F

import AD.Body.Lin as BL
import AD.Body.Lin.Tangent as BT
import AD.Linalg.Lin as LL
import AD.Linalg.Lin.Tangent as LT
import AD.Linalg.Lin.Transpose as LX

------------------------------------------------------------------------
-- The new linear generators

data ΛC : Obj → LObj Ty → LObj Ty → Set where
  lext   : ΛC 𝟙 (TanO (S f32)) (TanO (S f64))
  ltrunc : ΛC 𝟙 (TanO (S f64)) (TanO (S f32))

-- The primal input (x , i) of a gather: the data and the index tensor.
GP : Scalar → Scalar → ℕ → Prod → Prod → Obj
GP s t n Y Z = Tsr (ι (suc n) ⊗ Z) s × Tsr Y t

data ΛI : Obj → LObj Ty → LObj Ty → Set where
  lgatherIx  : ∀ s t n Y Z .{w : True (isWord t)} →
               ΛI (GP s t n Y Z) (TanO (GP s t n Y Z)) (TanO (Tsr (Y ⊗ Z) s))
  lscatterIx : ∀ s t n Y Z .{w : True (isWord t)} →
               ΛI (GP s t n Y Z) (TanO (Tsr (Y ⊗ Z) s)) (TanO (GP s t n Y Z))

------------------------------------------------------------------------
-- The linear signature of Full: the sum of the four

ΛF : Obj → LObj Ty → LObj Ty → Set
ΛF P X Y = ((BL.ΛB P X Y ⊎ ΛC P X Y) ⊎ (LL.ΛL P X Y ⊎ ΛI P X Y))

ΛFSig : LinSig
ΛFSig = record { Base = Ty ; Λ = ΛF }

open import Syntax.Lin.Core Σ ΛFSig

-- Embeddings of the Body and Linalg parts.
module Emb where
  hB : ∀ {A B} → Body A B → A F.⇒ B
  hB g = F.gen (inj₁ (inj₁ g))

  kB : ∀ {P X Y} → BL.ΛB P X Y → ΛF P X Y
  kB l = inj₁ (inj₁ l)

  hL : ∀ {A B} → Linalg A B → A F.⇒ B
  hL g = F.gen (inj₂ (inj₁ g))

  kL : ∀ {P X Y} → LL.ΛL P X Y → ΛF P X Y
  kL l = inj₂ (inj₁ l)

open Emb public
open import Syntax.Lin.Subst Body Σ BL.ΛB ΛF hB kB using () renaming (embL to embB)
open import Syntax.Lin.Subst Linalg Σ LL.ΛL ΛF hL kL using () renaming (embL to embL′)

------------------------------------------------------------------------
-- Linear derivatives

-- A cast between two floats casts the tangent; every other cast has
-- derivative 0.
castD : ∀ s t → Lin (S s) (TanO (S s)) (TanO (S t))
castD f32 f64 = lgen (inj₁ (inj₂ lext)) F.!
castD f64 f32 = lgen (inj₁ (inj₂ ltrunc)) F.!
castD s   t   = 0ˡ

Dᴸ : ∀ {A B} → Σ A B → Lin A (TanO A) (TanO B)
Dᴸ (inj₁ (inj₁ g))                  = embB (BT.Dᴸ g)
Dᴸ (inj₁ (inj₂ (lt s)))             = 0ˡ
Dᴸ (inj₁ (inj₂ (cast s t)))         = castD s t
Dᴸ (inj₂ (inj₁ l))                  = embL′ (LT.Dᴸ l)
Dᴸ (inj₂ (inj₂ (iota s n)))         = 0ˡ
Dᴸ (inj₂ (inj₂ (uitofpᵀ s t Z)))    = 0ˡ
Dᴸ (inj₂ (inj₂ (scalarᵀ s)))        = 0ˡ
Dᴸ (inj₂ (inj₂ (gather s t n Y Z {w}))) = lgen (inj₂ (inj₂ (lgatherIx s t n Y Z {w}))) F.id

------------------------------------------------------------------------
-- Transposes

Λᵀ : ∀ {P X Y} → ΛF P X Y → Lin P Y X
Λᵀ (inj₁ (inj₁ l))                    = embB (BL.Λᵀ l)
Λᵀ (inj₁ (inj₂ lext))                 = lgen (inj₁ (inj₂ ltrunc)) F.id
Λᵀ (inj₁ (inj₂ ltrunc))               = lgen (inj₁ (inj₂ lext)) F.id
Λᵀ (inj₂ (inj₁ l))                    = embL′ (LX.Λᵀ l)
Λᵀ (inj₂ (inj₂ (lgatherIx s t n Y Z {w})))  = lgen (inj₂ (inj₂ (lscatterIx s t n Y Z {w}))) F.id
Λᵀ (inj₂ (inj₂ (lscatterIx s t n Y Z {w}))) = lgen (inj₂ (inj₂ (lgatherIx s t n Y Z {w}))) F.id

import AD.Lin.Tangent {Σ} ΛF as T
open T.Extend Dᴸ public using (tan)
