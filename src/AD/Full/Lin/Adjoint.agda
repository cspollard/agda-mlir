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
open import Data.Fin.Base using (Fin; zero; suc; _↑ˡ_; _↑ʳ_; splitAt; cast)
import Data.Fin.Properties as FinP
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_) renaming (_+_ to _+ₙ_)
open import Data.Nat.Properties using (≡ᵇ⇒≡)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Level using (Lift; lift)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong) renaming (sym to ≡sym; trans to ≡trans)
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
open import Signature.Iota using (Iota; sliceIx; reshapeIx; sizeEqSym; concatPick)
open import Signature.Arith using (isWord)
import Signature.Real
open import Signature.Full using (Σ)
open import Linear.Index using (Prod; P; ⌜_⌝; ι; _⊗_)
open import Linear.Shape using (Shape; Pos; size) renaming (𝟏 to 𝟏ˢ; ι to ιˢ; _⊗_ to _⊗ˢ_; _⊕_ to _⊕ˢ_)
open import Linear.Shape.Flat using (toFin; fromFin; fromFin-toFin; toFin-fromFin)
import Linear.Sum as LSum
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
⟦ inj₂ (inj₂ (lslice s lo m hi Z)) ⟧ᴸ _ u =
  toVec s (tensor (ι m ⊗ Z) s) (λ { (i , z) → fromVec s (tensor (ι (lo +ₙ (m +ₙ hi)) ⊗ Z) s) u (sliceIx lo m hi i , z) })
⟦ inj₂ (inj₂ (lpad s lo m hi Z)) ⟧ᴸ _ u =
  toVec s (tensor (ι (lo +ₙ (m +ₙ hi)) ⊗ Z) s)
    (Linear.Einsum.Base.scatterᶠ (Raw s) (λ { (i , z) → sliceIx lo m hi i , z }) (fromVec s (tensor (ι m ⊗ Z) s) u))
⟦ inj₂ (inj₂ (lconcat s m n Z)) ⟧ᴸ _ (u , v) =
  toVec s (tensor (ι (m +ₙ n) ⊗ Z) s) λ { (i , z) →
    concatPick (fromVec s (tensor (ι m ⊗ Z) s) u) (fromVec s (tensor (ι n ⊗ Z) s) v) (splitAt m i) z }
⟦ inj₂ (inj₂ (lsplit s m n Z)) ⟧ᴸ _ w =
  toVec s (tensor (ι m ⊗ Z) s) (λ { (a , z) → fromVec s (tensor (ι (m +ₙ n) ⊗ Z) s) w (a ↑ˡ n , z) })
  , toVec s (tensor (ι n ⊗ Z) s) (λ { (b , z) → fromVec s (tensor (ι (m +ₙ n) ⊗ Z) s) w (m ↑ʳ b , z) })
⟦ inj₂ (inj₂ (lreshape s S T {eq})) ⟧ᴸ _ u =
  toVec s (tensor T s) (λ t → fromVec s (tensor S s) u (reshapeIx S T eq t))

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
adjΛ (inj₂ (inj₂ (lslice s lo m hi Z))) q b v d = sliceAdj s lo m hi Z b v
  where
    sliceAdj : ∀ s lo m hi Z b v →
               dot (TanO (Tsr (ι (lo +ₙ (m +ₙ hi)) ⊗ Z) s)) (⟦ inj₂ (inj₂ (lpad s lo m hi Z)) ⟧ᴸ q b) v
               ≈ dot (TanO (Tsr (ι m ⊗ Z) s)) b (⟦ inj₂ (inj₂ (lslice s lo m hi Z)) ⟧ᴸ q v)
    sliceAdj f32 lo m hi Z b v =
      trans (dotC (TanO (Tsr (ι (lo +ₙ (m +ₙ hi)) ⊗ Z) f32)) _ _)
            (trans (sym (gs-float f32 U.tt _ _ (λ _ → refl) v b))
                   (dotC (TanO (Tsr (ι m ⊗ Z) f32)) _ _))
    sliceAdj f64 lo m hi Z b v =
      trans (dotC (TanO (Tsr (ι (lo +ₙ (m +ₙ hi)) ⊗ Z) f64)) _ _)
            (trans (sym (gs-float f64 U.tt _ _ (λ _ → refl) v b))
                   (dotC (TanO (Tsr (ι m ⊗ Z) f64)) _ _))
    sliceAdj i1    _ _ _ _ _ _ = ≈refl
    sliceAdj i32   _ _ _ _ _ _ = ≈refl
    sliceAdj i64   _ _ _ _ _ _ = ≈refl
    sliceAdj index _ _ _ _ _ _ = ≈refl
adjΛ (inj₂ (inj₂ (lpad s lo m hi Z))) q b v d = padAdj s lo m hi Z b v
  where
    padAdj : ∀ s lo m hi Z b v →
             dot (TanO (Tsr (ι m ⊗ Z) s)) (⟦ inj₂ (inj₂ (lslice s lo m hi Z)) ⟧ᴸ q b) v
             ≈ dot (TanO (Tsr (ι (lo +ₙ (m +ₙ hi)) ⊗ Z) s)) b (⟦ inj₂ (inj₂ (lpad s lo m hi Z)) ⟧ᴸ q v)
    padAdj f32 lo m hi Z b v = gs-float f32 U.tt _ _ (λ _ → refl) b v
    padAdj f64 lo m hi Z b v = gs-float f64 U.tt _ _ (λ _ → refl) b v
    padAdj i1    _ _ _ _ _ _ = ≈refl
    padAdj i32   _ _ _ _ _ _ = ≈refl
    padAdj i64   _ _ _ _ _ _ = ≈refl
    padAdj index _ _ _ _ _ _ = ≈refl
adjΛ (inj₂ (inj₂ (lconcat s m n Z))) q b v d = concatAdj s m n Z b v
  where
    open CommutativeRing CR using (+-identityˡ; +-assoc)
    open LSum (Rs s₀) using (∑; ∑ᶠ; ∑-cong)
    open Semiring (Rs s₀) using (_*_)
    open BA using () renaming (dotTE to dotT)
    sumSplit : ∀ m n (f : Fin (m +ₙ n) → Car s₀) →
               ∑ᶠ m (λ a → f (a ↑ˡ n)) + ∑ᶠ n (λ b → f (m ↑ʳ b)) ≈ ∑ᶠ (m +ₙ n) f
    sumSplit zero    n f = +-identityˡ _
    sumSplit (suc m) n f = trans (+-assoc _ _ _) (+-cong ≈refl (sumSplit m n (λ i → f (suc i))))
    concatE : ∀ s e m n Z (b : P (ι (m +ₙ n) ⊗ Z) → Car s) (u : P (ι m ⊗ Z) → Car s) (v : P (ι n ⊗ Z) → Car s) →
              (∀ a → _≡_ (splitAt m {n} (a ↑ˡ n)) (inj₁ a)) →
              (∀ b′ → _≡_ (splitAt m {n} (m ↑ʳ b′)) (inj₂ b′)) →
              (dotT s (ι m ⊗ Z) e (λ { (a , z) → b (a ↑ˡ n , z) }) u + dotT s (ι n ⊗ Z) e (λ { (b′ , z) → b (m ↑ʳ b′ , z) }) v)
              ≈ dotT s (ι (m +ₙ n) ⊗ Z) e b (λ { (i , z) → concatPick u v (splitAt m {n} i) z })
    concatE s (yes refl) m n Z b u v eL eR =
      trans (+-cong (∑-cong ⌜ ι m ⊗ Z ⌝ (λ { (a , z) → reflexive (cong (λ r → b (a ↑ˡ n , z) * concatPick u v r z) (≡sym (eL a))) }))
                    (∑-cong ⌜ ι n ⊗ Z ⌝ (λ { (b′ , z) → reflexive (cong (λ r → b (m ↑ʳ b′ , z) * concatPick u v r z) (≡sym (eR b′))) })))
            (sumSplit m n (λ i → ∑ ⌜ Z ⌝ (λ z → b (i , z) * concatPick u v (splitAt m {n} i) z)))
    concatE s (no _) m n Z b u v _ _ = +-identityʳ _
    concatAdj : ∀ s m n Z b v →
                dot (TanO (Tsr (ι m ⊗ Z) s × Tsr (ι n ⊗ Z) s)) (⟦ inj₂ (inj₂ (lsplit s m n Z)) ⟧ᴸ q b) v
                ≈ dot (TanO (Tsr (ι (m +ₙ n) ⊗ Z) s)) b (⟦ inj₂ (inj₂ (lconcat s m n Z)) ⟧ᴸ q v)
    concatAdj f32 m n Z b (u , v) = concatE f32 (f32 ≟ˢ s₀) m n Z b u v (λ a → FinP.splitAt-↑ˡ m a n) (λ b′ → FinP.splitAt-↑ʳ m n b′)
    concatAdj f64 m n Z b (u , v) = concatE f64 (f64 ≟ˢ s₀) m n Z b u v (λ a → FinP.splitAt-↑ˡ m a n) (λ b′ → FinP.splitAt-↑ʳ m n b′)
    concatAdj i1    _ _ _ _ _ = +-identityʳ _
    concatAdj i32   _ _ _ _ _ = +-identityʳ _
    concatAdj i64   _ _ _ _ _ = +-identityʳ _
    concatAdj index _ _ _ _ _ = +-identityʳ _
adjΛ (inj₂ (inj₂ (lsplit s m n Z))) q b v d =
  trans (dotC (TanO (Tsr (ι (m +ₙ n) ⊗ Z) s)) _ _)
        (trans (sym (adjΛ (inj₂ (inj₂ (lconcat s m n Z))) q v b d))
               (dotC (TanO (Tsr (ι m ⊗ Z) s × Tsr (ι n ⊗ Z) s)) _ _))
adjΛ (inj₂ (inj₂ (lreshape s S T {eq}))) q b v d = reshapeAdj s b v
  where
    open LSum (Rs s₀) using (∑; ∑-cong; ∑-δˡ)
    open import Linear.Sum.Base (Raw s₀) using (δ; δᶠ)
    open Semiring (Rs s₀) using (_*_; 1#; *-congʳ; *-congˡ; *-identityˡ; *-identityʳ; zeroˡ; zeroʳ)
    cast-inv : ∀ {m n} .(e₁ : m ≡ n) .(e₂ : n ≡ m) (k : Fin m) → cast e₂ (cast e₁ k) ≡ k
    cast-inv {suc _} {suc _} _  _  zero    = refl
    cast-inv {suc m} {suc n} e₁ e₂ (suc k) = cong suc (cast-inv {m} {n} (cong Data.Nat.Base.pred e₁) (cong Data.Nat.Base.pred e₂) k)
    cast-inv {suc _} {zero}  () _  _
    φᵣ : P T → P S
    φᵣ = reshapeIx S T eq
    ψᵣ : P S → P T
    ψᵣ = reshapeIx T S (sizeEqSym S T eq)
    ψφ : ∀ t → ψᵣ (φᵣ t) ≡ t
    ψφ t = ≡trans (cong (fromFin ⌜ T ⌝) (≡trans (cong (cast _) (toFin-fromFin ⌜ S ⌝ _)) (cast-inv {size ⌜ T ⌝} {size ⌜ S ⌝} _ _ (toFin ⌜ T ⌝ t))))
                  (fromFin-toFin ⌜ T ⌝ t)
    φψ : ∀ s′ → φᵣ (ψᵣ s′) ≡ s′
    φψ s′ = ≡trans (cong (fromFin ⌜ S ⌝) (≡trans (cong (cast _) (toFin-fromFin ⌜ T ⌝ _)) (cast-inv {size ⌜ S ⌝} {size ⌜ T ⌝} _ _ (toFin ⌜ S ⌝ s′))))
                   (fromFin-toFin ⌜ S ⌝ s′)
    δᶠ-eq : ∀ {n} (i j : Fin n) → i ≡ j → δᶠ i j ≈ 1#
    δᶠ-eq zero    zero    refl = ≈refl
    δᶠ-eq (suc i) (suc j) e    = δᶠ-eq i j (FinP.suc-injective e)
    δᶠ-neq : ∀ {n} (i j : Fin n) → ¬ (i ≡ j) → δᶠ i j ≈ 0#
    δᶠ-neq zero    zero    n = ⊥-elim (n refl)
    δᶠ-neq zero    (suc j) _ = ≈refl
    δᶠ-neq (suc i) zero    _ = ≈refl
    δᶠ-neq (suc i) (suc j) n = δᶠ-neq i j (λ e → n (cong suc e))
    δ-eq : ∀ Q (a b : Pos Q) → a ≡ b → δ Q a b ≈ 1#
    δ-eq 𝟏ˢ      _        _        _    = ≈refl
    δ-eq (ιˢ n)  i        j        e    = δᶠ-eq i j e
    δ-eq (A ⊗ˢ B) (a , b)  (c , d)  e    =
      trans (*-congˡ (δ-eq B b d (cong proj₂ e))) (trans (*-identityʳ _) (δ-eq A a c (cong proj₁ e)))
    δ-eq (A ⊕ˢ B) (inj₁ a) (inj₁ c) e    = δ-eq A a c (inj₁-inj e)
      where inj₁-inj : ∀ {A B : Set} {x y : A} → _≡_ {A = A Data.Sum.Base.⊎ B} (inj₁ x) (inj₁ y) → x ≡ y
            inj₁-inj refl = refl
    δ-eq (A ⊕ˢ B) (inj₂ b) (inj₂ d) e    = δ-eq B b d (inj₂-inj e)
      where inj₂-inj : ∀ {A B : Set} {x y : B} → _≡_ {A = A Data.Sum.Base.⊎ B} (inj₂ x) (inj₂ y) → x ≡ y
            inj₂-inj refl = refl
    δ-neq : ∀ Q (a b : Pos Q) → ¬ (a ≡ b) → δ Q a b ≈ 0#
    δ-neq 𝟏ˢ      _        _        n = ⊥-elim (n refl)
    δ-neq (ιˢ n)  i        j        n′ = δᶠ-neq i j n′
    δ-neq (A ⊗ˢ B) (a , b)  (c , d)  n = go (toFin A a FinP.≟ toFin A c)
      where
        go : Dec (toFin A a ≡ toFin A c) → δ A a c * δ B b d ≈ 0#
        go (yes ea) = trans (*-congˡ (δ-neq B b d (λ eb → n (cong₂-pair {Pos A} {Pos B} (≡trans (≡sym (fromFin-toFin A a)) (≡trans (cong (fromFin A) ea) (fromFin-toFin A c))) eb)))) (zeroʳ _)
          where cong₂-pair : ∀ {X Y : Set} {x x′ : X} {y y′ : Y} → x ≡ x′ → y ≡ y′ → _≡_ {A = X ∧ₚ Y} (x , y) (x′ , y′)
                cong₂-pair refl refl = refl
        go (no ¬ea) = trans (*-congʳ (δ-neq A a c (λ ea → ¬ea (cong (toFin A) ea)))) (zeroˡ _)
    δ-neq (A ⊕ˢ B) (inj₁ a) (inj₁ c) n = δ-neq A a c (λ e → n (cong inj₁ e))
    δ-neq (A ⊕ˢ B) (inj₁ a) (inj₂ d) _ = ≈refl
    δ-neq (A ⊕ˢ B) (inj₂ b) (inj₁ c) _ = ≈refl
    δ-neq (A ⊕ˢ B) (inj₂ b) (inj₂ d) n = δ-neq B b d (λ e → n (cong inj₂ e))
    δ-bij : ∀ a b → δ ⌜ S ⌝ a (φᵣ b) ≈ δ ⌜ T ⌝ (ψᵣ a) b
    δ-bij a b = go (toFin ⌜ T ⌝ (ψᵣ a) FinP.≟ toFin ⌜ T ⌝ b)
      where
        go : Dec (toFin ⌜ T ⌝ (ψᵣ a) ≡ toFin ⌜ T ⌝ b) → δ ⌜ S ⌝ a (φᵣ b) ≈ δ ⌜ T ⌝ (ψᵣ a) b
        go (yes e) =
          let eqT : ψᵣ a ≡ b
              eqT = ≡trans (≡sym (fromFin-toFin ⌜ T ⌝ (ψᵣ a))) (≡trans (cong (fromFin ⌜ T ⌝) e) (fromFin-toFin ⌜ T ⌝ b))
          in trans (δ-eq ⌜ S ⌝ a (φᵣ b) (≡trans (≡sym (φψ a)) (cong φᵣ eqT))) (sym (δ-eq ⌜ T ⌝ (ψᵣ a) b eqT))
        go (no ¬e) =
          trans (δ-neq ⌜ S ⌝ a (φᵣ b) (λ eqS → ¬e (cong (toFin ⌜ T ⌝) (≡trans (cong ψᵣ eqS) (ψφ b)))))
                (sym (δ-neq ⌜ T ⌝ (ψᵣ a) b (λ eqT → ¬e (cong (toFin ⌜ T ⌝) eqT))))
    scat≡pull : ∀ (b : P T → Car s₀) (a : P S) → Linear.Einsum.Base.scatterᶠ (Raw s₀) φᵣ b a ≈ b (ψᵣ a)
    scat≡pull b a = trans (∑-cong ⌜ T ⌝ (λ t → *-congʳ (δ-bij a t))) (∑-δˡ ⌜ T ⌝ (ψᵣ a) b)
    reshapeF : ∀ s (fl : True (isFloat s)) b v →
               dot (TanO (Tsr S s)) (⟦ inj₂ (inj₂ (lreshape s T S {sizeEqSym S T eq})) ⟧ᴸ q b) v
               ≈ dot (TanO (Tsr T s)) b (⟦ inj₂ (inj₂ (lreshape s S T {eq})) ⟧ᴸ q v)
    reshapeF s fl b v = go s (s ≟ˢ s₀) fl b v
      where
        dotTE-no : ∀ s Q (e : Dec (s ≡ s₀)) → ¬ (s ≡ s₀) → ∀ a b → BA.dotTE s Q e a b ≈ 0#
        dotTE-no _ _ (yes p) n _ _ = ⊥-elim (n p)
        dotTE-no _ _ (no _)  _ _ _ = ≈refl
        go : ∀ s → Dec (s ≡ s₀) → (fl : True (isFloat s)) →
             ∀ b v →
             dot (TanO (Tsr S s)) (⟦ inj₂ (inj₂ (lreshape s T S {sizeEqSym S T eq})) ⟧ᴸ q b) v
             ≈ dot (TanO (Tsr T s)) b (⟦ inj₂ (inj₂ (lreshape s S T {eq})) ⟧ᴸ q v)
        go f32 (yes refl) _ b v =
          trans (∑-cong ⌜ S ⌝ (λ a → *-congʳ (sym (scat≡pull b a))))
                (trans (dotC (TanO (Tsr S f32)) _ _)
                       (trans (sym (gs-float f32 U.tt φᵣ φᵣ (λ _ → refl) v b)) (dotC (TanO (Tsr T f32)) _ _)))
        go f64 (yes refl) _ b v =
          trans (∑-cong ⌜ S ⌝ (λ a → *-congʳ (sym (scat≡pull b a))))
                (trans (dotC (TanO (Tsr S f64)) _ _)
                       (trans (sym (gs-float f64 U.tt φᵣ φᵣ (λ _ → refl) v b)) (dotC (TanO (Tsr T f64)) _ _)))
        go f32 (no ¬e) _ _ _ = trans (dotTE-no f32 S (f32 ≟ˢ s₀) ¬e _ _) (sym (dotTE-no f32 T (f32 ≟ˢ s₀) ¬e _ _))
        go f64 (no ¬e) _ _ _ = trans (dotTE-no f64 S (f64 ≟ˢ s₀) ¬e _ _) (sym (dotTE-no f64 T (f64 ≟ˢ s₀) ¬e _ _))
    reshapeAdj : ∀ s b v →
                 dot (TanO (Tsr S s)) (⟦ inj₂ (inj₂ (lreshape s T S {sizeEqSym S T eq})) ⟧ᴸ q b) v
                 ≈ dot (TanO (Tsr T s)) b (⟦ inj₂ (inj₂ (lreshape s S T {eq})) ⟧ᴸ q v)
    reshapeAdj f32 b v = reshapeF f32 U.tt b v
    reshapeAdj f64 b v = reshapeF f64 U.tt b v
    reshapeAdj i1    _ _ = ≈refl
    reshapeAdj i32   _ _ = ≈refl
    reshapeAdj i64   _ _ = ≈refl
    reshapeAdj index _ _ = ≈refl

-- The transpose theorem for every linear term over Full, on its domain:
--   DefL f x → ⟨ ⟦ fᵀ ⟧ x b , v ⟩ ≈ ⟨ b , ⟦ f ⟧ x v ⟩.
open Sem.Adjoint Λᵀ adjΛ public using (adjoint)

-- The same for the dagger that drops zeros (Syntax.Lin.Simplify).
open Sem.AdjointS Λᵀ adjΛ public using (adjointˢ)
