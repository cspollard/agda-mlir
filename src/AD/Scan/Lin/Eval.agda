{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Evaluating a linear term over `Σˢ = Full ⊕ Scan` at a direction,
-- as a program in `Σˢ` (`Maybe`):
--
--   ev : Lin Γ X Y → Maybe (Γ × lobj X ⇒Σˢ lobj Y)
--
-- `Full` linear generators delegate to `AD.Full.Lin.Eval.evΛ` lifted
-- via `embedFull`.  `lscanRev n step` calls `AD.Full.Lin.Emit.Rᵉ step`
-- and emits `scanRev n r` fed by the trajectory tape `scan n step`
-- (shared automatically with the primal pass by `Codegen.CSE`).
-- Returns `nothing` cleanly if `Rᵉ step` returns `nothing` (no silent
-- fallback).
------------------------------------------------------------------------

module AD.Scan.Lin.Eval where

open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty using (Obj; Ty; _×_)
open import Syntax.Lin.Obj using (LObj)
open import Signature.Full using (Σ)
open import Signature.Scan using (Scan; scan; scanRev; Σˢ; Tape; embedFull)
import Syntax.Free Σ as F
open import Syntax.Free Σˢ hiding (Δ)
import AD.Full.Lin as FL
import AD.Full.Lin.Eval as FE
import AD.Full.Lin.Emit as FEm
open FE public using (lobj)
open import AD.Scan.Lin
open import Syntax.Lin.Core Σˢ ΛΣˢSig

private
  variable
    Γ : Obj
    X Y : LObj Ty

evΛ : ∀ {P X Y Γ} → ΛΣˢ P X Y → Γ ⇒ P → Maybe (Γ × lobj X ⇒ lobj Y)
evΛ (inj₁ l) p =
  FE.evΛ l F.id >>= λ e → just (embedFull e ∘ ⟨ p ∘ π₁ , π₂ ⟩)
evΛ (inj₂ (lscanFwd n step)) p = nothing
evΛ (inj₂ (lscanRev n {Q} {X′} {S} step)) p =
  FEm.Rᵉ step >>= λ r →
  let pIn   = p ∘ π₁
      qIn   = π₁ ∘ pIn
      xsIn  = π₁ ∘ π₂ ∘ pIn
      tape  = gen (inj₂ (scan n step)) ∘ pIn
      dtape = embedFull (FEm.fromCot (Tape (Data.Nat.Base.suc n) S)) ∘ π₂
      rev   = gen (inj₂ (scanRev n r)) ∘ ⟨ ⟨ qIn , ⟨ xsIn , tape ⟩ ⟩ , dtape ⟩
  in just (embedFull (FEm.toCot (Q × (Tape n X′ × S))) ∘ rev)
  where import Data.Nat.Base

ev : Lin Γ X Y → Maybe (Γ × lobj X ⇒ lobj Y)
ev idˡ          = just π₂
ev (g ∘ˡ f)     = ev f >>= λ f′ → ev g >>= λ g′ → just (g′ ∘ ⟨ π₁ , f′ ⟩)
ev 0ˡ           = just (embedFull (FE.zeroO _) ∘ !)
ev (f +ˡ g)     = ev f >>= λ f′ → ev g >>= λ g′ → just (embedFull (FE.plusO _) ∘ ⟨ f′ , g′ ⟩)
ev π₁ˡ          = just (π₁ ∘ π₂)
ev π₂ˡ          = just (π₂ ∘ π₂)
ev ⟨ f , g ⟩ˡ   = ev f >>= λ f′ → ev g >>= λ g′ → just ⟨ f′ , g′ ⟩
ev [ f , g ]ˡ   = ev f >>= λ f′ → ev g >>= λ g′ →
                  just (embedFull (FE.plusO _) ∘ ⟨ f′ ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩ , g′ ∘ ⟨ π₁ , π₂ ∘ π₂ ⟩ ⟩)
ev (lgen l p)   = evΛ l p
