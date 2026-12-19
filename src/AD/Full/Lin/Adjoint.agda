{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The semantic model of the linear signature of Signature.Full
-- (AD.Full.Lin) in any lawful model, and `adjΛ`: the transpose theorem
-- for every linear term over Full (ADPlan.md, Stage 3b.1).
--
-- The Body and Linalg generators are read as in AD.Body.Lin.Adjoint and
-- AD.Linalg.Lin.Semantics (embedded terms keep their semantics:
-- Syntax.Lin.SubstSem), so their adjoint laws are reused.  New:
--
--   lext, ltrunc    the cast of the tangent between f32 and f64; their
--                   laws need neither type to be s₀ (the pairing lives
--                   at s₀): the same restriction as AD.Full.Semantics's
--                   DefCast, here the domain of the generator;
--   lgatherIx       v ↦ (y , z) ↦ v (φ (y , z)), φ (y , z) = (clamp (i y) , z)
--   lscatterIx      the sum over the fibres of φ
--
-- the last two adjoint by `gs-float`, for any function φ.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring; CommutativeRing)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Full.Lin.Adjoint {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Empty using (⊥)
open import Data.Nat.Base using (suc)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Level using (Lift; lift)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Syntax.Ty
open import Syntax.DecEq using (_≟ˢ_)
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉; _⊕_)
open import Syntax.Lin.Space using (module Vec)
open import Signature.Arith using (S; isFloat)
open import Signature.Real using (Body)
open import Signature.Cmp using (Cmp)
open import Signature.Linalg using (Linalg; Tsr)
open import Signature.Iota using (Iota)
open import Signature.Arith using (isWord)
import Signature.Real
open import Signature.Full using (Σ)
open import Linear.Index using (P; ⌜_⌝; ι; _⊗_)
import Linear.Einsum.Base
open import AD.Tan using (TanO)
open import AD.Full.Lin
import AD.Body.Lin as BL
import AD.Linalg.Lin as LL
import AD.Linalg.Lin.Transpose as LX
import Syntax.Free Σ as F

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car; RefCC)
import Signature.Real
import Signature.Cmp
import Signature.Linalg
import Signature.Iota
module BodyR = Signature.Real.Reference Raw ops
module CmpR  = Signature.Cmp.Reference Raw cops
module LinR  = Signature.Linalg.Reference Raw ops
module IotaR = Signature.Iota.Reference Raw (RealOps.bits ops)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (Gens; ⟦_⟧ₒ)
import AD.Body.Lin.Adjoint Rs ops s₀ law as BA
import AD.Linalg.Lin.Adjoint Rs ops s₀ law as LA
open import AD.Linalg.Lin.Semantics Rs ops s₀ law
  using (fromVec; toVec; fromVec-toVec; fvt)
  renaming (⟦_⟧ᴸ to ⟦_⟧ᴸᴸ; Defᴸ to Defᴸᴸ)
open BA using (space; K) renaming (⟦_⟧ᴸ to ⟦_⟧ᴸᴮ; Defᴸ to Defᴸᴮ)
open Vec K Ty space using (Vec; dot; zeroV; plusV)
import Syntax.Lin.Model Σ ΛFSig K space ⟦_⟧ᵀ as Mod

module Sm s = Semiring (Rs s)
module O = RealOps ops

------------------------------------------------------------------------
-- The reference semantics of Full

-- (that of the specification, so the theorems speak of the same ⟦_⟧)
open import AD.Full.Semantics Rs ops cops s₀ law using (⟦_⟧ᴳ)

------------------------------------------------------------------------
-- The semantics and domains of the linear generators

-- The index map of a gather: the clamped index, then the rest.
φ : ∀ t n {Y Z} → (P Y → Car t) → P (Y ⊗ Z) → P (ι (suc n) ⊗ Z)
φ t n i (y , z) = Signature.Real.BitOps.clampᵇ (RealOps.bits ops) t n (i y) , z

⟦_⟧ᴸ : ∀ {P X Y} → ΛF P X Y → ⟦ P ⟧ₒ → Vec X → Vec Y
⟦ inj₁ (inj₁ l) ⟧ᴸ = ⟦ l ⟧ᴸᴮ
⟦ inj₁ (inj₂ lext) ⟧ᴸ _ v = CmpOps.castᶜ cops f32 f64 v
⟦ inj₁ (inj₂ ltrunc) ⟧ᴸ _ v = CmpOps.castᶜ cops f64 f32 v
⟦ inj₂ (inj₁ l) ⟧ᴸ = ⟦ l ⟧ᴸᴸ
⟦ inj₂ (inj₂ (lgatherIx s t n Y Z)) ⟧ᴸ (_ , i) (u , _) =
  toVec s (tensor (Y ⊗ Z) s) (λ yz → fromVec s (tensor (ι (suc n) ⊗ Z) s) u (φ t n i yz))
⟦ inj₂ (inj₂ (lscatterIx s t n Y Z)) ⟧ᴸ (_ , i) w =
  toVec s (tensor (ι (suc n) ⊗ Z) s)
    (Linear.Einsum.Base.scatterᶠ (Raw s) (φ t n i) (fromVec s (tensor (Y ⊗ Z) s) w))
  , zeroV (TanO (Tsr Y t))

-- A cast of the tangent needs neither float to be s₀.
Defᴸ : ∀ {P X Y} → ΛF P X Y → ⟦ P ⟧ₒ → Set ℓ₂
Defᴸ (inj₁ (inj₁ l)) = Defᴸᴮ l
Defᴸ (inj₁ (inj₂ lext)) _ = Lift ℓ₂ ((¬ f32 ≡ s₀) ∧ₚ (¬ f64 ≡ s₀))
Defᴸ (inj₁ (inj₂ ltrunc)) _ = Lift ℓ₂ ((¬ f64 ≡ s₀) ∧ₚ (¬ f32 ≡ s₀))
Defᴸ (inj₂ (inj₁ l)) = Defᴸᴸ l
Defᴸ (inj₂ (inj₂ _)) _ = ⊤

module Sem = Mod.Semantics ⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ

------------------------------------------------------------------------
-- adjΛ

private
  CR : CommutativeRing c ℓ
  CR = record { isCommutativeRing = IsOrderedHeytingField.isCommutativeRing (LawfulReal.isOrderedHeytingField law) }
    where open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

open CommutativeRing CR using (_≈_; _+_; 0#; setoid; sym; trans; +-cong; +-identityʳ; reflexive) renaming (refl to ≈refl)
open import Data.Empty using (⊥-elim)
import Data.Unit.Base as U
open import Syntax.Lin.Space using (Space)
open import AD.Body.Semantics Rs ops s₀ law using (dotS)
open LA using (gs-float; dotC)
open Vec K Ty space using (dot-0ˡᵛ; dot-0ʳᵛ)
import Relation.Binary.Reasoning.Setoid setoid as SR
import Syntax.Lin.SubstSem Body Σ BL.ΛB ΛF Emb.hB Emb.kB K space ⟦_⟧ᵀ as SB
import Syntax.Lin.SubstSem Linalg Σ LL.ΛL ΛF Emb.hL Emb.kL K space ⟦_⟧ᵀ as SL

private
  dotS-no : ∀ s e → ¬ (s ≡ s₀) → ∀ (x y : Car s) → dotS s e x y ≈ 0#
  dotS-no s (yes p) n x y = ⊥-elim (n p)
  dotS-no s (no _)  n x y = ≈refl

  -- A cast of tangents, with neither float at s₀: both sides are 0.
  castAdj : ∀ s t → ¬ s ≡ s₀ → ¬ t ≡ s₀ → ∀ (f : Car s → Car t) (g : Car t → Car s) (b : Car t) (v : Car s) →
            dotS s (s ≟ˢ s₀) (g b) v ≈ dotS t (t ≟ˢ s₀) b (f v)
  castAdj s t ns nt f g b v = trans (dotS-no s (s ≟ˢ s₀) ns _ _) (sym (dotS-no t (t ≟ˢ s₀) nt _ _))

-- The gather and its transpose through the data-dependent index.
module Ix s t n Y Z .{w : True (isWord t)} (q : ⟦ GP s t n Y Z ⟧ₒ) where
  φq : P (Y ⊗ Z) → P (ι (suc n) ⊗ Z)
  φq = φ t n (proj₂ q)

  X₁ = TanO (Tsr (ι (suc n) ⊗ Z) s)
  X₂ = TanO (Tsr Y t)
  Y₁ = TanO (Tsr (Y ⊗ Z) s)

  gatherF : ∀ (fl : True (isFloat s)) (b : Vec Y₁) (v₁ : Vec X₁) (v₂ : Vec X₂) →
            dot (X₁ ⊕ X₂) (⟦ inj₂ (inj₂ (lscatterIx s t n Y Z {w})) ⟧ᴸ q b) (v₁ , v₂)
            ≈ dot Y₁ b (⟦ inj₂ (inj₂ (lgatherIx s t n Y Z {w})) ⟧ᴸ q (v₁ , v₂))
  gatherF fl b v₁ v₂ = begin
    dot X₁ sc v₁ + dot X₂ (zeroV X₂) v₂   ≈⟨ +-cong ≈refl (dot-0ˡᵛ X₂ v₂) ⟩
    dot X₁ sc v₁ + 0#                     ≈⟨ +-identityʳ _ ⟩
    dot X₁ sc v₁                          ≈⟨ dotC X₁ _ _ ⟩
    dot X₁ v₁ sc                          ≈⟨ sym (gs-float s fl φq φq (λ _ → refl) v₁ b) ⟩
    dot Y₁ (toVec s (tensor (Y ⊗ Z) s) (λ yz → fromVec s (tensor (ι (suc n) ⊗ Z) s) v₁ (φq yz))) b
                                          ≈⟨ dotC Y₁ _ _ ⟩
    dot Y₁ b (toVec s (tensor (Y ⊗ Z) s) (λ yz → fromVec s (tensor (ι (suc n) ⊗ Z) s) v₁ (φq yz))) ∎
    where
      open SR
      sc = toVec s (tensor (ι (suc n) ⊗ Z) s)
             (Linear.Einsum.Base.scatterᶠ (Raw s) φq (fromVec s (tensor (Y ⊗ Z) s) b))

  scatterF : ∀ (fl : True (isFloat s)) (b₁ : Vec X₁) (b₂ : Vec X₂) (v : Vec Y₁) →
             dot Y₁ (⟦ inj₂ (inj₂ (lgatherIx s t n Y Z {w})) ⟧ᴸ q (b₁ , b₂)) v
             ≈ dot (X₁ ⊕ X₂) (b₁ , b₂) (⟦ inj₂ (inj₂ (lscatterIx s t n Y Z {w})) ⟧ᴸ q v)
  scatterF fl b₁ b₂ v = begin
    dot Y₁ (toVec s (tensor (Y ⊗ Z) s) (λ yz → fromVec s (tensor (ι (suc n) ⊗ Z) s) b₁ (φq yz))) v
                                         ≈⟨ gs-float s fl φq φq (λ _ → refl) b₁ v ⟩
    dot X₁ b₁ sc                         ≈⟨ sym (+-identityʳ _) ⟩
    dot X₁ b₁ sc + 0#                    ≈⟨ +-cong ≈refl (sym (dot-0ʳᵛ X₂ b₂)) ⟩
    dot X₁ b₁ sc + dot X₂ b₂ (zeroV X₂)  ∎
    where
      open SR
      sc = toVec s (tensor (ι (suc n) ⊗ Z) s)
             (Linear.Einsum.Base.scatterᶠ (Raw s) φq (fromVec s (tensor (Y ⊗ Z) s) v))

gatherIxAdj : ∀ s t n Y Z .{w : True (isWord t)} (q : ⟦ GP s t n Y Z ⟧ₒ)
              (b : Vec (TanO (Tsr (Y ⊗ Z) s))) (v : Vec (TanO (GP s t n Y Z))) →
              dot (TanO (GP s t n Y Z)) (Sem.⟦ Λᵀ (inj₂ (inj₂ (lgatherIx s t n Y Z {w}))) ⟧ˡ q b) v
              ≈ dot (TanO (Tsr (Y ⊗ Z) s)) b (⟦ inj₂ (inj₂ (lgatherIx s t n Y Z {w})) ⟧ᴸ q v)
gatherIxAdj f32   t n Y Z {w} q b (v₁ , v₂) = Ix.gatherF f32 t n Y Z {w} q U.tt b v₁ v₂
gatherIxAdj f64   t n Y Z {w} q b (v₁ , v₂) = Ix.gatherF f64 t n Y Z {w} q U.tt b v₁ v₂
gatherIxAdj i1    t n Y Z {w} q b (v₁ , v₂) = trans (+-cong ≈refl (dot-0ˡᵛ (TanO (Tsr Y t)) v₂)) (+-identityʳ _)
gatherIxAdj i32   t n Y Z {w} q b (v₁ , v₂) = trans (+-cong ≈refl (dot-0ˡᵛ (TanO (Tsr Y t)) v₂)) (+-identityʳ _)
gatherIxAdj i64   t n Y Z {w} q b (v₁ , v₂) = trans (+-cong ≈refl (dot-0ˡᵛ (TanO (Tsr Y t)) v₂)) (+-identityʳ _)
gatherIxAdj index t n Y Z {w} q b (v₁ , v₂) = trans (+-cong ≈refl (dot-0ˡᵛ (TanO (Tsr Y t)) v₂)) (+-identityʳ _)

scatterIxAdj : ∀ s t n Y Z .{w : True (isWord t)} (q : ⟦ GP s t n Y Z ⟧ₒ)
               (b : Vec (TanO (GP s t n Y Z))) (v : Vec (TanO (Tsr (Y ⊗ Z) s))) →
               dot (TanO (Tsr (Y ⊗ Z) s)) (Sem.⟦ Λᵀ (inj₂ (inj₂ (lscatterIx s t n Y Z {w}))) ⟧ˡ q b) v
               ≈ dot (TanO (GP s t n Y Z)) b (⟦ inj₂ (inj₂ (lscatterIx s t n Y Z {w})) ⟧ᴸ q v)
scatterIxAdj f32   t n Y Z {w} q (b₁ , b₂) v = Ix.scatterF f32 t n Y Z {w} q U.tt b₁ b₂ v
scatterIxAdj f64   t n Y Z {w} q (b₁ , b₂) v = Ix.scatterF f64 t n Y Z {w} q U.tt b₁ b₂ v
scatterIxAdj i1    t n Y Z {w} q (b₁ , b₂) v = sym (trans (+-cong ≈refl (dot-0ʳᵛ (TanO (Tsr Y t)) b₂)) (+-identityʳ _))
scatterIxAdj i32   t n Y Z {w} q (b₁ , b₂) v = sym (trans (+-cong ≈refl (dot-0ʳᵛ (TanO (Tsr Y t)) b₂)) (+-identityʳ _))
scatterIxAdj i64   t n Y Z {w} q (b₁ , b₂) v = sym (trans (+-cong ≈refl (dot-0ʳᵛ (TanO (Tsr Y t)) b₂)) (+-identityʳ _))
scatterIxAdj index t n Y Z {w} q (b₁ , b₂) v = sym (trans (+-cong ≈refl (dot-0ʳᵛ (TanO (Tsr Y t)) b₂)) (+-identityʳ _))

adjΛ : ∀ {P X Y} (l : ΛF P X Y) (q : ⟦ P ⟧ₒ) (b : Vec Y) (v : Vec X) →
       Defᴸ l q → dot X (Sem.⟦ Λᵀ l ⟧ˡ q b) v ≈ dot Y b (⟦ l ⟧ᴸ q v)
adjΛ {X = X} (inj₁ (inj₁ l)) q b v d =
  trans (reflexive (cong (λ u → dot X u v)
          (SB.embL-sem BodyR.⟦_⟧ᴳ ⟦_⟧ᴸᴮ Defᴸᴮ ⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ (λ _ _ → refl) (λ _ _ _ → refl) (BL.Λᵀ l) q b)))
        (BA.adjΛ l q b v d)
adjΛ (inj₁ (inj₂ lext))   q b v (lift (n₃₂ , n₆₄)) =
  castAdj f32 f64 n₃₂ n₆₄ (CmpOps.castᶜ cops f32 f64) (CmpOps.castᶜ cops f64 f32) b v
adjΛ (inj₁ (inj₂ ltrunc)) q b v (lift (n₆₄ , n₃₂)) =
  castAdj f64 f32 n₆₄ n₃₂ (CmpOps.castᶜ cops f64 f32) (CmpOps.castᶜ cops f32 f64) b v
adjΛ {X = X} (inj₂ (inj₁ l)) q b v d =
  trans (reflexive (cong (λ u → dot X u v)
          (SL.embL-sem LinR.⟦_⟧ᴳ ⟦_⟧ᴸᴸ Defᴸᴸ ⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ (λ _ _ → refl) (λ _ _ _ → refl) (LX.Λᵀ l) q b)))
        (LA.adjΛ l q b v d)
adjΛ (inj₂ (inj₂ (lgatherIx s t n Y Z {w}))) q b v d = gatherIxAdj s t n Y Z {w} q b v
adjΛ (inj₂ (inj₂ (lscatterIx s t n Y Z {w}))) q b v d = scatterIxAdj s t n Y Z {w} q b v

-- The transpose theorem for every linear term over Full, on its domain:
--   DefL f x → ⟨ ⟦ fᵀ ⟧ x b , v ⟩ ≈ ⟨ b , ⟦ f ⟧ x v ⟩.
open Sem.Adjoint Λᵀ adjΛ public using (adjoint)

-- The same for the dagger that drops zeros (Syntax.Lin.Simplify).
open Sem.AdjointS Λᵀ adjΛ public using (adjointˢ)
