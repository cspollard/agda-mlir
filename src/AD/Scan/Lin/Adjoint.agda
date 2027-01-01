{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The semantic model of the linear signature of `Σˢ = Full ⊕ Scan`
-- (`AD.Scan.Lin`) in any lawful model, and `adjΛ`: the transpose
-- theorem for every linear term over `Σˢ`.
--
-- `Full` linear generators are embedded via `Syntax.Lin.SubstSem`
-- (reusing `AD.Full.Lin.Adjoint.adjΛ`).  For `lscanFwd` / `lscanRev`,
-- `lscanRev n step` evaluates the backward sweep using `AD.Full.Lin.Emit.cot step`,
-- which is adjoint to `lscanFwd n step` by induction on `n` using
-- `AD.Full.Lin.Adjoint.adjointˢ (FL.tan step)` and `AD.Scan.Lin.TapeVec`.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Scan.Lin.Adjoint {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Fin.Base as Fin using (Fin; zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)

open import Syntax.Ty using (Ty; Obj; _×_)
open import AD.Tan using (TanO)
open import Signature.Full using (Σ)
open import Signature.Scan using (Scan; Σˢ; Tape)
import Syntax.Free Σ as F
import AD.Full.Lin as FL
import AD.Full.Lin.Emit as FEmit
open import AD.Scan.Lin
open import AD.Scan.Semantics Rs ops cops s₀ law
  using (⟦_⟧ᴳ; tailTape; headLastTape; scanTape)
import AD.Full.Semantics Rs ops cops s₀ law as FullSem
import AD.Full.Lin.Adjoint Rs ops cops s₀ law as FullAdj
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K)
open import AD.Linalg.Lin.Adjoint Rs ops s₀ law using (dotC)
open import Syntax.Lin.Space using (module Vec)
open Vec K Ty space using (Vec; zeroV; plusV; dot; dot-0ˡᵛ; dot-+ˡᵛ)
open import AD.Scan.Lin.TapeVec Rs ops s₀ law
  using (atVec; mkVec; tailVec; headLastVec; snocVec; addLastVec;
         dot-tape-zero; dot-tape-snoc; dot-tape-addLast)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; RefCC)
open import Syntax.Free.Universal Σˢ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ)
open Semiring (Rs s₀)
  using (_≈_; _+_; 0#; +-cong; +-identityˡ; +-identityʳ; +-assoc; +-comm; reflexive)
  renaming (refl to ≈refl; sym to ≈sym; trans to ≈trans)

------------------------------------------------------------------------
-- Linear-fibre semantics of lscanFwd and lscanRev

scanFwdV : ∀ {Q X S} (n : ℕ) (step : Q × (X × S) F.⇒ S) →
           ⟦ Q × (Tape n X × S) ⟧ₒ →
           Vec (TanO (Q × (Tape n X × S))) →
           Vec (TanO (Tape (suc n) S))
scanFwdV {S = S} zero step _ (_ , _ , ds₀) =
  snocVec S (mkVec S (λ ())) ds₀
scanFwdV {X = X} {S = S} (suc m) step (p , xs , s₀) (dp , dxs , ds₀) =
  let prevP = scanTape m step (p , tailTape X xs , s₀)
      prevV = scanFwdV m step (p , tailTape X xs , s₀) (dp , tailVec X dxs , ds₀)
      sₘ    = headLastTape S prevP
      tₘ    = headLastVec S prevV
      xₘ    = headLastTape X xs
      dxₘ   = headLastVec X dxs
      tNext = FullAdj.Sem.⟦ FL.tan step ⟧ˡ (p , (xₘ , sₘ)) (dp , (dxₘ , tₘ))
  in snocVec S prevV tNext

scanRevV : ∀ {Q X S} (n : ℕ) (step : Q × (X × S) F.⇒ S) →
           ⟦ Q × (Tape n X × S) ⟧ₒ →
           Vec (TanO (Tape (suc n) S)) →
           Vec (TanO (Q × (Tape n X × S)))
scanRevV {Q} {X} {S} zero step _ dtape =
  zeroV (TanO Q) , (mkVec X (λ ()) , atVec S dtape Fin.zero)
scanRevV {Q} {X} {S} (suc m) step (p , xs , s₀) dtape =
  let prevP  = scanTape m step (p , tailTape X xs , s₀)
      sₘ     = headLastTape S prevP
      xₘ     = headLastTape X xs
      bLast  = headLastVec S dtape
      res    = FullAdj.Sem.⟦ FEmit.cot step ⟧ˡ (p , (xₘ , sₘ)) bLast
      dpₘ    = proj₁ res
      dxₘ    = proj₁ (proj₂ res)
      dsₘ    = proj₂ (proj₂ res)
      dtape′ = addLastVec S (tailVec S dtape) dsₘ
      prev   = scanRevV m step (p , tailTape X xs , s₀) dtape′
  in plusV (TanO Q) (proj₁ prev) dpₘ
   , (snocVec X (proj₁ (proj₂ prev)) dxₘ , proj₂ (proj₂ prev))

DefScanL : ∀ {Q X S} (n : ℕ) (step : Q × (X × S) F.⇒ S) →
           ⟦ Q × (Tape n X × S) ⟧ₒ → Set ℓ₂
DefScanL zero    step _             = ⊤
DefScanL {X = X} {S = S} (suc m) step (p , xs , s₀) =
  let prevP = scanTape m step (p , tailTape X xs , s₀)
  in DefScanL m step (p , tailTape X xs , s₀)
     ∧ₚ FullAdj.Sem.DefL (FL.tan step) (p , (headLastTape X xs , headLastTape S prevP))

------------------------------------------------------------------------
-- Semantics of ΛΣˢ

⟦_⟧ᴸ : ∀ {P X Y} → ΛΣˢ P X Y → ⟦ P ⟧ₒ → Vec X → Vec Y
⟦ inj₁ l ⟧ᴸ                 = FullAdj.⟦ l ⟧ᴸ
⟦ inj₂ (lscanFwd n step) ⟧ᴸ = scanFwdV n step
⟦ inj₂ (lscanRev n step) ⟧ᴸ = scanRevV n step

Defᴸ : ∀ {P X Y} → ΛΣˢ P X Y → ⟦ P ⟧ₒ → Set ℓ₂
Defᴸ (inj₁ l)                 = FullAdj.Defᴸ l
Defᴸ (inj₂ (lscanFwd n step)) = DefScanL n step
Defᴸ (inj₂ (lscanRev n step)) = DefScanL n step

import Syntax.Lin.Model Σˢ ΛΣˢSig K space ⟦_⟧ᵀ as Mod
module Sem = Mod.Semantics ⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ

------------------------------------------------------------------------
-- Algebraic helper and adjointness of lscanFwd / lscanRev

private
  -- (a₁ + a₂) + ((b₁ + b₂) + c) ≈ (a₁ + (b₁ + c)) + (a₂ + b₂)
  rearr : ∀ a₁ a₂ b₁ b₂ c →
          (a₁ + a₂) + ((b₁ + b₂) + c) ≈ (a₁ + (b₁ + c)) + (a₂ + b₂)
  rearr a₁ a₂ b₁ b₂ c =
    let s1 : (b₁ + b₂) + c ≈ (b₁ + c) + b₂
        s1 = ≈trans (+-assoc b₁ b₂ c) (≈trans (+-cong ≈refl (+-comm b₂ c)) (≈sym (+-assoc b₁ c b₂)))
        s2 : (a₁ + a₂) + ((b₁ + c) + b₂) ≈ (a₁ + (b₁ + c)) + (a₂ + b₂)
        s2 = ≈trans (+-assoc a₁ a₂ ((b₁ + c) + b₂))
             (≈trans (+-cong ≈refl
               (≈trans (≈sym (+-assoc a₂ (b₁ + c) b₂))
               (≈trans (+-cong (+-comm a₂ (b₁ + c)) ≈refl)
                       (+-assoc (b₁ + c) a₂ b₂))))
                     (≈sym (+-assoc a₁ (b₁ + c) (a₂ + b₂))))
    in ≈trans (+-cong ≈refl s1) s2

  -- (u + v) + (w + z) ≈ u + (w + (z + v))
  groupStep : ∀ u v w z → (u + v) + (w + z) ≈ u + (w + (z + v))
  groupStep u v w z =
    ≈trans (+-assoc u v (w + z))
           (+-cong ≈refl
             (≈trans (+-comm v (w + z))
                     (+-assoc w z v)))

  dot-tape-snocˡ : ∀ {m} A (v : Vec (TanO (Tape m A))) (x : Vec (TanO A))
                   (b : Vec (TanO (Tape (suc m) A))) →
                   dot (TanO (Tape (suc m) A)) (snocVec A v x) b
                   ≈ dot (TanO (Tape m A)) v (tailVec A b) + dot (TanO A) x (headLastVec A b)
  dot-tape-snocˡ A v x b =
    ≈trans (dotC (TanO (Tape _ A)) (snocVec A v x) b)
           (≈trans (dot-tape-snoc A b v x)
                   (+-cong (dotC (TanO (Tape _ A)) (tailVec A b) v)
                           (dotC (TanO A) (headLastVec A b) x)))

  adj-scan : ∀ {Q X S} (n : ℕ) (step : Q × (X × S) F.⇒ S)
             (x : ⟦ Q × (Tape n X × S) ⟧ₒ)
             (dtape : Vec (TanO (Tape (suc n) S)))
             (v : Vec (TanO (Q × (Tape n X × S)))) →
             DefScanL n step x →
             dot (TanO (Q × (Tape n X × S))) (scanRevV n step x dtape) v
             ≈ dot (TanO (Tape (suc n) S)) dtape (scanFwdV n step x v)
  adj-scan {Q} {X} {S} zero step _ dtape (dp , dxs , ds₀) _ =
    let lhs = ≈trans (+-cong (dot-0ˡᵛ (TanO Q) dp)
                             (≈trans (+-cong (dot-tape-zero X (mkVec X (λ ())) dxs) ≈refl)
                                     (+-identityˡ _)))
                     (+-identityˡ _)
        rhs = ≈trans (dot-tape-snoc S dtape (mkVec S (λ ())) ds₀)
                     (≈trans (+-cong (dot-tape-zero S (tailVec S dtape) (mkVec S (λ ()))) ≈refl)
                             (+-identityˡ _))
    in ≈trans lhs (≈sym rhs)
  adj-scan {Q} {X} {S} (suc m) step (p , xs , s₀) dtape (dp , dxs , ds₀) (defM , defLast) =
    let prevP  = scanTape m step (p , tailTape X xs , s₀)
        prevV  = scanFwdV m step (p , tailTape X xs , s₀) (dp , tailVec X dxs , ds₀)
        sₘ     = headLastTape S prevP
        tₘ     = headLastVec S prevV
        xₘ     = headLastTape X xs
        dxₘ    = headLastVec X dxs
        bLast  = headLastVec S dtape
        res    = FullAdj.Sem.⟦ FEmit.cot step ⟧ˡ (p , (xₘ , sₘ)) bLast
        dpₘ    = proj₁ res
        dxₘ′   = proj₁ (proj₂ res)
        dsₘ    = proj₂ (proj₂ res)
        dtape′ = addLastVec S (tailVec S dtape) dsₘ
        prev   = scanRevV m step (p , tailTape X xs , s₀) dtape′
        ih     = adj-scan m step (p , tailTape X xs , s₀) dtape′ (dp , tailVec X dxs , ds₀) defM
        stepAdj = FullAdj.adjointˢ (FL.tan step) (p , (xₘ , sₘ)) bLast (dp , (dxₘ , tₘ)) defLast
        splitL = ≈trans (+-cong (dot-+ˡᵛ (TanO Q) (proj₁ prev) dpₘ dp)
                                (+-cong (dot-tape-snocˡ X (proj₁ (proj₂ prev)) dxₘ′ dxs) ≈refl))
                        (rearr (dot (TanO Q) (proj₁ prev) dp)
                               (dot (TanO Q) dpₘ dp)
                               (dot (TanO (Tape m X)) (proj₁ (proj₂ prev)) (tailVec X dxs))
                               (dot (TanO X) dxₘ′ dxₘ)
                               (dot (TanO S) (proj₂ (proj₂ prev)) ds₀))
        withIH = ≈trans splitL
                        (+-cong (≈trans ih (dot-tape-addLast S (tailVec S dtape) prevV dsₘ)) ≈refl)
        grouped = ≈trans withIH
                         (groupStep (dot (TanO (Tape (suc m) S)) (tailVec S dtape) prevV)
                                    (dot (TanO S) dsₘ tₘ)
                                    (dot (TanO Q) dpₘ dp)
                                    (dot (TanO X) dxₘ′ dxₘ))
    in ≈trans grouped
              (≈trans (+-cong ≈refl stepAdj)
                      (≈sym (dot-tape-snoc S dtape prevV
                               (FullAdj.Sem.⟦ FL.tan step ⟧ˡ (p , (xₘ , sₘ)) (dp , (dxₘ , tₘ))))))

------------------------------------------------------------------------
-- Generator adjointness and headline transpose theorems

import Syntax.Lin.SubstSem Σ Σˢ FL.ΛF ΛΣˢ Emb.hF Emb.kF K space ⟦_⟧ᵀ as SF

adjΛ : ∀ {P X Y} (l : ΛΣˢ P X Y) (p : ⟦ P ⟧ₒ) (b : Vec Y) (v : Vec X) →
       Defᴸ l p → dot X (Sem.⟦ Λᵀ l ⟧ˡ p b) v ≈ dot Y b (⟦ l ⟧ᴸ p v)
adjΛ {X = X} (inj₁ l) p b v d =
  ≈trans (reflexive (cong (λ u → dot X u v)
            (SF.embL-sem FullSem.⟦_⟧ᴳ FullAdj.⟦_⟧ᴸ FullAdj.Defᴸ ⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ
              (λ _ _ → refl) (λ _ _ _ → refl) (FL.Λᵀ l) p b)))
         (FullAdj.adjΛ l p b v d)
adjΛ (inj₂ (lscanFwd n step)) p b v d = adj-scan n step p b v d
adjΛ (inj₂ (lscanRev n {Q} {X} {S} step)) p b v d =
  ≈trans (dotC (TanO (Tape (suc n) S)) (scanFwdV n step p b) v)
         (≈trans (≈sym (adj-scan n step p v b d))
                 (dotC (TanO (Q × (Tape n X × S))) (scanRevV n step p v) b))

open Sem.Adjoint Λᵀ adjΛ public using (adjoint)
open Sem.AdjointS Λᵀ adjΛ public using (adjointˢ)
