{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Lawful semantic specification of `Σˢ = Full ⊕ Scan` in any lawful
-- model (`Semantics.Lawful.LawfulReal` at float scalar `s₀`).
--
-- Extends `AD.Full.Semantics` with:
--   - `⟦_⟧ᴳ` : reference semantics of `Σˢ` (`scanTape`, `scanRevTape`)
--   - `Tscan`: forward tangent propagation along the trajectory tape
--              for arbitrary carry object `S`, per-step input `X`,
--              and immutable parameters `Q`
--   - `DefScan`: domain condition (`Def step` at every trajectory step)
--   - `Tᴳ`, `Defᴳ`, `module M`: `AD.Model` instance for `Σˢ`
--
-- `scanRev` has empty differentiation domain (`Lift ℓ₂ ⊥`) and zero
-- tangent (1st-order AD only; 2nd-order tensor AD is parked in
-- PLAN.md §4.6).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Scan.Semantics {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Empty using (⊥)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧ₚ_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Level using (Lift)

open import Syntax.Ty using (Obj; _×_)
open import Signature.Full using (Σ)
open import Signature.Scan using (Scan; scan; scanRev; Σˢ; Tape; module Reference)
import Syntax.Free Σ as F
import AD.Full.Semantics Rs ops cops s₀ law as FS

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car; RefCC)
import AD.Model {Σˢ} (Rs s₀) ⟦_⟧ᵀ as Base
open import Syntax.Free.Universal Σˢ RefCC ⟦_⟧ᵀ using (Gens; ⟦_⟧ₒ)
open Reference Raw ops cops public
  using (zeroT; plusT; zeroO; plusO; atTapeT; atTape; mkTapeT; mkTape;
         tailTape; headLastTape; snocFin; snocTape; addLastT; addLastO;
         scanTape; scanRevTape)

------------------------------------------------------------------------
-- Reference semantics of Σˢ

⟦_⟧ᴳ : Gens
⟦ inj₁ g ⟧ᴳ                  = FS.⟦ g ⟧ᴳ
⟦ inj₂ (scan n step) ⟧ᴳ      = scanTape n step
⟦ inj₂ (scanRev n r) ⟧ᴳ      = scanRevTape n r

------------------------------------------------------------------------
-- Forward tangent and domain for `scan n step`

Tscan : ∀ {Q X S} (n : ℕ) (step : Q × (X × S) F.⇒ S) →
        ⟦ Q × (Tape n X × S) ⟧ₒ → ⟦ Q × (Tape n X × S) ⟧ₒ →
        ⟦ Tape (suc n) S ⟧ₒ
Tscan {S = S} zero step _ (_ , _ , ds₀) = mkTape S (λ _ → ds₀)
Tscan {X = X} {S = S} (suc m) step (p , xs , s₀) (dp , dxs , ds₀) =
  let prevP = scanTape m step (p , tailTape X xs , s₀)
      prevT = Tscan m step (p , tailTape X xs , s₀) (dp , tailTape X dxs , ds₀)
      sₘ    = headLastTape S prevP
      tₘ    = headLastTape S prevT
      xₘ    = headLastTape X xs
      dxₘ   = headLastTape X dxs
      tNext = FS.M.T step (p , (xₘ , sₘ)) (dp , (dxₘ , tₘ))
  in snocTape S prevT tNext

DefScan : ∀ {Q X S} (n : ℕ) (step : Q × (X × S) F.⇒ S) →
          ⟦ Q × (Tape n X × S) ⟧ₒ → Set ℓ₂
DefScan zero    step _             = ⊤
DefScan {X = X} {S = S} (suc m) step (p , xs , s₀) =
  let prevP = scanTape m step (p , tailTape X xs , s₀)
  in DefScan m step (p , tailTape X xs , s₀)
     ∧ₚ FS.M.Def step (p , (headLastTape X xs , headLastTape S prevP))

------------------------------------------------------------------------
-- AD.Model for Σˢ

Tᴳ : ∀ {A B} → Σˢ A B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
Tᴳ (inj₁ g)                  = FS.Tᴳ g
Tᴳ (inj₂ (scan n step))      = Tscan n step
Tᴳ (inj₂ (scanRev n {Q} {X} {S} r)) _ _ = zeroO (Q × (Tape n X × S))

Defᴳ : ∀ {A B} → Σˢ A B → ⟦ A ⟧ₒ → Set ℓ₂
Defᴳ (inj₁ g)              = FS.Defᴳ g
Defᴳ (inj₂ (scan n step))  = DefScan n step
Defᴳ (inj₂ (scanRev n r))  _ = Lift ℓ₂ ⊥

module M = Base.Model ⟦_⟧ᴳ FS.dotᵗ Tᴳ Defᴳ
