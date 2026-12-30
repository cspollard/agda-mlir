{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The linear part of forward mode for the full signature is the
-- semantic tangent (ADPlan.md, Stage 3b.1): for every f of
-- Signature.Full,
--
--   T f x v  ∼  ⟦ tan f ⟧ˡ x u        (T-rel)
--
-- where T is the specification of AD.Full.Semantics (the T the reverse
-- mode is proved against), tan f is the linear part of D⃗ f
-- (AD.Full.Lin.Forward), and v ∼ u relates a tangent v to a direction u
-- as in AD.Linalg.Lin.Correct (entry by entry at a float, nothing at an
-- integer, whose tangent is the zero object).  Together with
-- AD.Full.Lin.Adjoint this says the transposed linear part of D⃗ f is
-- adjoint to T f: the reverse mode D⃖ is correct for the Full signature.
--
-- The Body generators are read through AD.Body.Lin.Link, the Linalg
-- ones as in AD.Linalg.Lin.Correct (the body's derivative there is
-- AD.Forward.Body's T, equal to AD.Body.Semantics's by T≡), the new ones
-- directly.  There is no bundle functor D for Full (the emitted forward
-- pipeline is Linalg-only), so D-correct is not repeated here.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Full.Lin.Correct {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Bool.Base using (_∧_) renaming (T to True)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.Sum.Base using (inj₁; inj₂)
import Data.Unit.Base as U
open import Data.Nat.Base using (suc; _+_)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; trans; sym; subst)

open import Syntax.Ty
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉; _⊕_)
open import Syntax.Lin.Space using (module Vec)
open import Signature.Arith using (S; isFloat; add; mul; const)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos; tanh; log1p; expm1; absf; erf; floor; ceil; powf; atan2; xori; shrui; shli; remui; uitofp; select)
open import Signature.Cmp using (Cmp; lt; cast)
open import Signature.Linalg using (Linalg; map; reduce; mapReduce; scatterᵃ; sumᶜ; maxᶜ; Maps; Ins; Args; Tsr)
open import Data.Fin.Base using (Fin; splitAt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Signature.Iota using (Iota; iota; uitofpᵀ; scalarᵀ; gather; scatterAdd; slice; pad; concat; reshape; sliceIx; reshapeIx; concatPick)
open import Signature.Full using (Σ)
open import Linear.Index using (P; ι; _⊗_; ⌜_⌝)
open import Linear.Index.Affine using (⟦_⟧ᵃ)
import Linear.Sum.Base
import Linear.Einsum.Base
open import AD.Tan using (TanO)
open import AD.Full.Lin
import AD.Body.Lin as BL
import AD.Linalg.Lin as LL
import AD.Body.Lin.Tangent as BT
import AD.Linalg.Lin.Tangent as LT
import Syntax.Free Σ as F
open import Syntax.Free Σ using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car; RefCC)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
import Signature.Real
import Signature.Linalg
module LinR  = Signature.Linalg.Reference Raw ops
import AD.Forward.Body Rs ops s₀ law as FB
import AD.Body.Semantics Rs ops s₀ law as BC
import AD.Body.Lin.Link Rs ops s₀ law as BLink
import AD.Body.Lin.Adjoint Rs ops s₀ law as BA
open import AD.Linalg.Lin.Semantics Rs ops s₀ law using (fromVec; toVec; fvt; gatherT)
open import AD.Linalg.Lin.Correct Rs ops s₀ law using (Rel; RelS; RelT; gather-rel)
open import AD.Full.Semantics Rs ops cops s₀ law using (Tᴳ; ⟦_⟧ᴳ; module M)
open import AD.Full.Lin.Adjoint Rs ops cops s₀ law using (module Sem; φ; ⟦_⟧ᴸ; Defᴸ)
open import Signature.Linalg.Pointwise Raw ops using (combine-resp; gen-resp)
open BA using (space; K) renaming (⟦_⟧ᴸ to ⟦_⟧ᴸᴮ; Defᴸ to Defᴸᴮ)
import Syntax.Lin.SubstSem Body Σ BL.ΛB ΛF Emb.hB Emb.kB K space ⟦_⟧ᵀ as SB
import Syntax.Lin.SubstSem Linalg Σ LL.ΛL ΛF Emb.hL Emb.kL K space ⟦_⟧ᵀ as SL
module BodyR = Signature.Real.Reference Raw ops
open import AD.Linalg.Lin.Semantics Rs ops s₀ law using () renaming (⟦_⟧ᴸ to ⟦_⟧ᴸᴸ; Defᴸ to Defᴸᴸ; module Sem to LSem)
open Vec K Ty space using (Vec; zeroV)

module Sm s = Semiring (Rs s)
open M using (T)
open Interpret ⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧ᴹ)

------------------------------------------------------------------------
-- The Body generators, through AD.Body.Lin.Link

toLink : ∀ A v u → Rel A v u → BLink.Rel A v u
toLink 𝟙            _        _        _        = tt
toLink (‵ scalar s) v        u        r        = r
toLink (‵ tensor Z s) v      u        r        = tt
toLink (A × B) (v , w) (u , u′) (r , r′) = toLink A v u r , toLink B w u′ r′

-- A Body generator's result is a scalar, where the two relations agree.
outRel : ∀ {A B} (σ : Body A B) v u → BLink.Rel B v u → Rel B v u
outRel (inj₁ (add s))     v u r = r
outRel (inj₁ (mul s))     v u r = r
outRel (inj₁ (const s n)) v u r = r
outRel (inj₂ (sub s))     v u r = r
outRel (inj₂ (div s))     v u r = r
outRel (inj₂ (max s))     v u r = r
outRel (inj₂ (ge s))      v u r = r
outRel (inj₂ (exp s))     v u r = r
outRel (inj₂ (log s))     v u r = r
outRel (inj₂ (sqrt s))    v u r = r
outRel (inj₂ (sin s))     v u r = r
outRel (inj₂ (cos s))     v u r = r
outRel (inj₂ (tanh s))    v u r = r
outRel (inj₂ (log1p s))   v u r = r
outRel (inj₂ (expm1 s))   v u r = r
outRel (inj₂ (absf s))    v u r = r
outRel (inj₂ (erf s))     v u r = r
outRel (inj₂ (floor s))   v u r = r
outRel (inj₂ (ceil s))    v u r = r
outRel (inj₂ (powf s))    v u r = r
outRel (inj₂ (atan2 s))   v u r = r
outRel (inj₂ (xori s))    v u r = r
outRel (inj₂ (shrui s))   v u r = r
outRel (inj₂ (shli s))    v u r = r
outRel (inj₂ (remui s))   v u r = r
outRel (inj₂ (uitofp s t)) v u r = r
outRel (inj₂ (select s))   v u r = r

------------------------------------------------------------------------
-- The generators

-- The zero tangent of a tensor is related to the zero tensor.
zeroRel : ∀ s Q → Rel (Tsr Q s) (λ _ → Sm.0# s) (zeroV (TanO (Tsr Q s)))
zeroRel f32   Q = λ fl p → refl
zeroRel f64   Q = λ fl p → refl
zeroRel i1    Q = λ ()
zeroRel i32   Q = λ ()
zeroRel i64   Q = λ ()
zeroRel index Q = λ ()

-- The Linalg generators, as in AD.Linalg.Lin.Correct, against the
-- body's derivative of AD.Body.Semantics (equal to AD.Forward.Body's).
linT : ∀ {A B} (σ : Linalg A B) (x v : ⟦ A ⟧ₒ) (u : Vec (TanO A)) →
       Rel A v u → Rel B (Tᴳ (inj₂ (inj₁ σ)) x v) (LSem.⟦ LT.Dᴸ σ ⟧ˡ x u)
linT (map s {Z} fs b) xs vs us r = λ fl z →
  trans (FB.T≡ b (LinR.gatherAll fs xs z) (LinR.gatherAll fs vs z))
 (trans (cong (FB.T b (LinR.gatherAll fs xs z)) (gather-rel s fl fs vs us r z))
        (sym (fvt s Z fl _ z)))
linT (reduce s sumᶜ {Z} {T} g) x v u r = λ fl t →
  trans (combine-resp s sumᶜ g (r fl) t) (sym (fvt s T fl _ t))
linT (reduce s maxᶜ {Z} {T} g {w}) x v u r = λ fl t →
  trans (combine-resp s sumᶜ g
           (λ z → trans (cong (Sm._*_ s _) (r fl z)) (sym (fvt s Z fl _ z))) t)
        (sym (fvt s T fl _ t))
linT (mapReduce s sumᶜ {Z} {Ss} {T} fs g b) xs vs us r = λ fl t →
  trans (combine-resp s sumᶜ g
           (λ z → trans (FB.T≡ b (LinR.gatherAll fs xs z) (LinR.gatherAll fs vs z))
                 (trans (cong (FB.T b (LinR.gatherAll fs xs z)) (gather-rel s fl fs vs us r z))
                        (sym (fvt s Z fl _ z)))) t)
        (sym (fvt s T fl _ t))
linT (mapReduce s maxᶜ {Z} {Ss} {T} fs g b {w}) xs vs us r = λ fl t →
  trans (combine-resp s sumᶜ g
           (λ z → trans (cong (Sm._*_ s _)
                           (trans (FB.T≡ b (LinR.gatherAll fs xs z) (LinR.gatherAll fs vs z))
                           (trans (cong (FB.T b (LinR.gatherAll fs xs z)) (gather-rel s fl fs vs us r z))
                                  (sym (fvt s Z fl _ z)))))
                        (sym (fvt s Z fl _ z))) t)
        (sym (fvt s T fl _ t))
linT (scatterᵃ s {Z} {T} g) x v u r = λ fl t →
  trans (gen-resp (scatterᵃ s g) (r fl) t) (sym (fvt s T fl _ t))

Tᴳ-rel : ∀ {A B} (σ : Σ A B) (x v : ⟦ A ⟧ₒ) (u : Vec (TanO A)) →
         Rel A v u → Rel B (Tᴳ σ x v) (Sem.⟦ Dᴸ σ ⟧ˡ x u)
Tᴳ-rel {A} {B} (inj₁ (inj₁ g)) x v u r =
  subst (Rel B (BC.Tᴳ g x v))
    (sym (SB.embL-sem BodyR.⟦_⟧ᴳ ⟦_⟧ᴸᴮ Defᴸᴮ ⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ (λ _ _ → refl) (λ _ _ _ → refl)
            (BT.Dᴸ g) x u))
    (outRel g _ _ (BLink.linkΣ g x v u (toLink A v u r)))
Tᴳ-rel (inj₁ (inj₂ (lt s))) x v u r = λ ()
Tᴳ-rel (inj₁ (inj₂ (cast s i1)))    x v u r = λ ()
Tᴳ-rel (inj₁ (inj₂ (cast s i32)))   x v u r = λ ()
Tᴳ-rel (inj₁ (inj₂ (cast s i64)))   x v u r = λ ()
Tᴳ-rel (inj₁ (inj₂ (cast s index))) x v u r = λ ()
Tᴳ-rel (inj₁ (inj₂ (cast f32 f64))) x v u r = λ fl → cong (CmpOps.castᶜ cops f32 f64) (r U.tt)
Tᴳ-rel (inj₁ (inj₂ (cast f64 f32))) x v u r = λ fl → cong (CmpOps.castᶜ cops f64 f32) (r U.tt)
Tᴳ-rel (inj₁ (inj₂ (cast f32 f32 {()}))) x v u r
Tᴳ-rel (inj₁ (inj₂ (cast f64 f64 {()}))) x v u r
Tᴳ-rel (inj₁ (inj₂ (cast i1 f32)))    x v u r = λ fl → refl
Tᴳ-rel (inj₁ (inj₂ (cast i32 f32)))   x v u r = λ fl → refl
Tᴳ-rel (inj₁ (inj₂ (cast i64 f32)))   x v u r = λ fl → refl
Tᴳ-rel (inj₁ (inj₂ (cast index f32))) x v u r = λ fl → refl
Tᴳ-rel (inj₁ (inj₂ (cast i1 f64)))    x v u r = λ fl → refl
Tᴳ-rel (inj₁ (inj₂ (cast i32 f64)))   x v u r = λ fl → refl
Tᴳ-rel (inj₁ (inj₂ (cast i64 f64)))   x v u r = λ fl → refl
Tᴳ-rel (inj₁ (inj₂ (cast index f64))) x v u r = λ fl → refl
Tᴳ-rel {B = B} (inj₂ (inj₁ σ)) x v u r =
  subst (Rel B _)
    (sym (SL.embL-sem LinR.⟦_⟧ᴳ ⟦_⟧ᴸᴸ Defᴸᴸ ⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ (λ _ _ → refl) (λ _ _ _ → refl)
            (LT.Dᴸ σ) x u))
    (linT σ x v u r)
Tᴳ-rel (inj₂ (inj₂ (iota s n)))         x v u r = zeroRel s (ι n)
Tᴳ-rel (inj₂ (inj₂ (uitofpᵀ s t Z)))    x v u r = zeroRel t Z
Tᴳ-rel (inj₂ (inj₂ (scalarᵀ s)))        x v u r = zeroRel s _
Tᴳ-rel (inj₂ (inj₂ (gather s t n Y Z))) (_ , i) (vx , _) (ux , _) (r₁ , _) = λ fl → λ { (y , z) →
  trans (r₁ fl (φ t n i (y , z))) (sym (fvt s (Y ⊗ Z) fl _ (y , z))) }
Tᴳ-rel (inj₂ (inj₂ (scatterAdd s t n Y Z))) (_ , i) (vv , _) (uv , _) (r₁ , _) = λ fl t′ →
  trans (Linear.Sum.Base.∑-cong≡ (Raw s) (Linear.Index.⌜ Y ⊗ Z ⌝) (λ yz →
           cong (Sm._*_ s _) (r₁ fl yz)))
        (sym (fvt s (ι (suc n) ⊗ Z) fl _ t′))
Tᴳ-rel (inj₂ (inj₂ (slice s lo m hi Z))) _ vx ux r = λ fl → λ { (i , z) →
  trans (r fl (sliceIx lo m hi i , z)) (sym (fvt s (ι m ⊗ Z) fl _ (i , z))) }
Tᴳ-rel (inj₂ (inj₂ (pad s lo m hi Z))) _ vx ux r = λ fl t′ →
  trans (Linear.Sum.Base.∑-cong≡ (Raw s) (⌜ ι m ⊗ Z ⌝) (λ yz → cong (Sm._*_ s _) (r fl yz)))
        (sym (fvt s (ι (lo + (m + hi)) ⊗ Z) fl _ t′))
Tᴳ-rel (inj₂ (inj₂ (concat s m n Z))) _ (vx , vy) (ux , uy) (r₁ , r₂) = λ fl → λ { (i , z) →
  trans (pick fl (splitAt m i) z) (sym (fvt s (ι (m + n) ⊗ Z) fl _ (i , z))) }
  where
    pick : ∀ .(fl : True (isFloat s)) (s′ : Fin m ⊎ Fin n) (z : P Z) →
           concatPick vx vy s′ z ≡ concatPick (fromVec s (tensor (ι m ⊗ Z) s) ux) (fromVec s (tensor (ι n ⊗ Z) s) uy) s′ z
    pick fl (inj₁ a) z = r₁ fl (a , z)
    pick fl (inj₂ b) z = r₂ fl (b , z)
Tᴳ-rel (inj₂ (inj₂ (reshape s S T {eq}))) _ vx ux r = λ fl t →
  trans (r fl (reshapeIx S T eq t)) (sym (fvt s T fl _ t))

------------------------------------------------------------------------
-- Every morphism

T-rel : ∀ {A B} (f : A ⇒ B) (x v : ⟦ A ⟧ₒ) (u : Vec (TanO A)) →
        Rel A v u → Rel B (T f x v) (Sem.⟦ tan f ⟧ˡ x u)
T-rel id          x v u r = r
T-rel (_∘_ {C = C} g f) x v u r =
  subst (Rel C _) (sym (Sem.reindex-sem f (tan g) x (Sem.⟦ tan f ⟧ˡ x u)))
        (T-rel g (⟦ f ⟧ᴹ x) (T f x v) (Sem.⟦ tan f ⟧ˡ x u) (T-rel f x v u r))
T-rel (gen σ)     x v u r = Tᴳ-rel σ x v u r
T-rel !           x v u r = tt
T-rel π₁          x (v₁ , v₂) (u₁ , u₂) (r₁ , r₂) = r₁
T-rel π₂          x (v₁ , v₂) (u₁ , u₂) (r₁ , r₂) = r₂
T-rel ⟨ f , g ⟩   x v u r = T-rel f x v u r , T-rel g x v u r
