{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- `ev` computes the semantics of a linear term over Full (ADPlan.md,
-- Stage 3b.2): where `ev t` is defined, it is the program whose
-- evaluation at a point and a direction is that of `t`,
--
--   Eq X v′ v  →  Eq Y (⟦ e ⟧ (x , v′)) (⟦ t ⟧ˡ x v)      (EvSem)
--
-- Tensors are functions and --safe has no extensionality, so Eq is
-- entry by entry on tensors (Signature.Linalg.Pointwise.Rᵗ) and
-- equality on scalars; the direction of an integer type is the zero
-- object, so carries nothing.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Full.Lin.EvalSem {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Bool.Base using () renaming (T to True)
import Data.Bool.Base
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Nat.Properties using (+-identityʳ)
open import Signature.Iota using (sliceIx; reshapeIx; concatPick)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧ₚ_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
import Data.Unit.Base as U
open import Level using (lift)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym; subst)
open import Algebra.Bundles.Raw using (RawSemiring)
open import Linear.Sum.Base using (∑-cong≡)
import Linear.Sum.Base as SBase
open import Linear.Index using (⌜_⌝)

open import Syntax.Ty
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉) renaming (_⊕_ to _⊕ˡ_)
open import Syntax.Lin.Space using (module Vec)
open import Signature.Arith using (S; isFloat; isWord)
open import Signature.Real using (Body)
open import Signature.Linalg using (Linalg; Tsr; Ins; Args; Maps; map; scatterᵃ; sumᶜ; maxᶜ; _∷_; [])
open import Signature.Full using (Σ)
open import Linear.Index using (P; ι; _⊗_)
import Linear.Index as I
open import Linear.Index.Affine using (_⇒ᵃ_; ⟦_⟧ᵃ; idᵃ; fromⁱ; ⟦⟧-fromⁱ)
import Linear.Einsum.Base
open import AD.Tan using (TanSig; TanO)
open import AD.Full.Lin
open import AD.Full.Lin.Eval
import Signature.Real
import AD.Body.Lin.EvalSem Rs ops s₀ law as BES
import AD.Body.Lin.Link Rs ops s₀ law as BLink
import AD.Body.Lin.Eval as BE
import AD.Body.Lin.Tangent as BT
import AD.Forward.Body Rs ops s₀ law as FB
open import AD.Body.Lin.Scalar using (scO; &-intro)
open import AD.Linalg.Lin.Semantics Rs ops s₀ law using (toVecA; fromVecA; fromVec-toVec; gatherT; contrib; scatterIns)
open import AD.Body.Lin.Adjoint Rs ops s₀ law using () renaming (module Sem to BSem)
open import Signature.Linalg.MapFuse.Base using (_++ᵐ_; L; R)
open import AD.Forward.Linalg.Syntax using (maskᴮ; geᴮ)
import Signature.Linalg
import Syntax.Free Σ as F
import AD.Body.Lin as BL
import AD.Linalg.Lin as LL
import Syntax.Free Body as B
import Syntax.Lin.Dagger Body BL.ΛBSig as BDg
open BDg.Transpose BL.Λᵀ using (_ᵀ)
import Syntax.Lin.Simplify Body BL.ΛBSig as BSimp
open BSimp.Transposeˢ BL.Λᵀ using (_ᵀˢ)
open import Syntax.Free Σ using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car; RefCC; fromℕ)
open import AD.Share Raw ops using (count)
open import Signature.Linalg.Pointwise Raw ops using (Rᵗ)
open import AD.Full.Semantics Rs ops cops s₀ law using (⟦_⟧ᴳ)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open Interpret ⟦_⟧ᴳ using (⟦_⟧)
import AD.Full.Lin.Adjoint Rs ops cops s₀ law as FA
open FA using (⟦_⟧ᴸ; module Sem)
open import AD.Linalg.Lin.Semantics Rs ops s₀ law using (fromVec; toVec)
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K)
open Vec K Ty space using (Vec; zeroV; plusV)
open import Syntax.Lin.Core Σ ΛFSig

module Sm s = Semiring (Rs s)
module LinR = Signature.Linalg.Reference Raw ops
module BodyR = Signature.Real.Reference Raw ops

------------------------------------------------------------------------
-- The relation between a direction as a value and as a vector

Eq : ∀ X → ⟦ lobj X ⟧ₒ → Vec X → Set c
Eq 𝟘          _        _        = ⊤
Eq ⌈ t ⌉      a        b        = Rᵗ t a b
Eq (X ⊕ˡ Y)   (a₁ , a₂) (b₁ , b₂) = Eq X a₁ b₁ ∧ₚ Eq Y a₂ b₂

idᵃ-sem : ∀ Z (z : P Z) → ⟦ idᵃ Z ⟧ᵃ z ≡ z
idᵃ-sem Z z = trans (⟦⟧-fromⁱ (I.idⁱ Z) z) (I.⟦⟧-id Z z)

eq-zero : ∀ Y {A} (x : ⟦ A ⟧ₒ) → Eq Y (⟦ zeroO Y {A} ⟧ x) (zeroV Y)
eq-zero 𝟘                 x = tt
eq-zero ⌈ scalar s ⌉      x = refl
eq-zero ⌈ tensor Z s ⌉    x = λ p → refl
eq-zero (X ⊕ˡ Y)          x = eq-zero X x , eq-zero Y x

eq-plus : ∀ Y {a a′ : ⟦ lobj Y ⟧ₒ} {b b′ : Vec Y} →
          Eq Y a b → Eq Y a′ b′ → Eq Y (⟦ plusO Y ⟧ (a , a′)) (plusV Y b b′)
eq-plus 𝟘               e e′ = tt
eq-plus ⌈ scalar s ⌉    e e′ = cong₂ (Sm._+_ s) e e′
eq-plus ⌈ tensor Z s ⌉  {a} {a′} {b} {b′} e e′ = λ p →
  cong₂ (Sm._+_ s) (trans (cong a (idᵃ-sem Z p)) (e p)) (trans (cong a′ (idᵃ-sem Z p)) (e′ p))
eq-plus (X ⊕ˡ Y) {a₁ , a₂} {a₁′ , a₂′} {b₁ , b₂} {b₁′ , b₂′} (e₁ , e₂) (e₁′ , e₂′) =
  eq-plus X e₁ e₁′ , eq-plus Y e₂ e₂′

------------------------------------------------------------------------
-- The statement, for the result of ev (a Maybe)

EvSem : ∀ {Γ X Y} → Lin Γ X Y → Maybe (Γ × lobj X ⇒ lobj Y) → Set c
EvSem t nothing  = ⊤
EvSem {X = X} {Y} t (just e) =
  ∀ x v′ v → Eq X v′ v → Eq Y (⟦ e ⟧ (x , v′)) (Sem.⟦ t ⟧ˡ x v)

-- The Body generators.
evB-sem : ∀ {P X Y Γ} (l : BL.ΛB P X Y) (p : Γ ⇒ P) →
          EvSem (lgen (kB l) p) (just (evΛB l p))
evB-sem (BL.mulL s)         p x v′ v e = cong (Sm._*_ s (⟦ p ⟧ x)) e
evB-sem (BL.mulR s)         p x v′ v e = cong (λ a → Sm._*_ s a (⟦ p ⟧ x)) e
evB-sem (BL.divR s {fl})    p x v′ v e = cong (λ a → RealOps._÷_ ops s a (⟦ p ⟧ x)) e
evB-sem (BL.negl s {fl})    p x v′ v e = cong (RealOps._−_ ops s (Sm.0# s)) e
evB-sem (BL.subl s {fl})    p x (v₁′ , v₂′) (v₁ , v₂) (e₁ , e₂) =
  cong₂ (RealOps._−_ ops s) e₁ e₂

-- The casts.
evC-sem : ∀ {P X Y Γ} (l : ΛC P X Y) (p : Γ ⇒ P) →
          EvSem (lgen (inj₁ (inj₂ l)) p) (just (evΛC l p))
evC-sem lext   p x v′ v e = cong (CmpOps.castᶜ cops f32 f64) e
evC-sem ltrunc p x v′ v e = cong (CmpOps.castᶜ cops f64 f32) e

------------------------------------------------------------------------
-- A direction of a float type is a value of the type

from-eq : ∀ s t .(fl : True (isFloat s)) {a : ⟦ lobj (TanSig s t) ⟧ₒ} {u : Vec (TanSig s t)} →
          Eq (TanSig s t) a u → Rᵗ t (⟦ fromTanSc s t fl ⟧ a) (fromVec s t u)
from-eq f32   t fl e = e
from-eq f64   t fl e = e
from-eq i1    t ()
from-eq i32   t ()
from-eq i64   t ()
from-eq index t ()

to-eq : ∀ s t .(fl : True (isFloat s)) {w w′ : ⟦ t ⟧ᵀ} →
        Rᵗ t w w′ → Eq (TanSig s t) (⟦ toTanSc s t fl ⟧ w) (toVec s t w′)
to-eq f32   t fl e = e
to-eq f64   t fl e = e
to-eq i1    t ()
to-eq i32   t ()
to-eq i64   t ()
to-eq index t ()

-- A linear map on tensors given by a program and its semantics.
viaT-sem : ∀ s t₁ t₂ .(fl : True (isFloat s)) {Γ P} (h : ‵ t₁ ⇒ ‵ t₂) (hv : ⟦ t₁ ⟧ᵀ → ⟦ t₂ ⟧ᵀ)
           (l : ΛF P (TanSig s t₁) (TanSig s t₂)) (p : Γ ⇒ P) →
           (∀ w w′ → Rᵗ t₁ w w′ → Rᵗ t₂ (⟦ h ⟧ w) (hv w′)) →
           (∀ q u → ⟦ l ⟧ᴸ q u ≡ toVec s t₂ (hv (fromVec s t₁ u))) →
           EvSem (lgen l p) (just (viaT s t₁ t₂ fl h))
viaT-sem s t₁ t₂ fl h hv l p resp eqs x a u e =
  subst (Eq (TanSig s t₂) _) (sym (eqs (⟦ p ⟧ x) u)) (to-eq s t₂ fl (resp _ _ (from-eq s t₁ fl e)))

-- Summing over fibres, entry by entry.
scat-cong : ∀ s {Z T} (φ φ′ : P Z → P T) {v v′ : P Z → Car s} →
            (∀ z → φ z ≡ φ′ z) → (∀ z → v z ≡ v′ z) →
            ∀ t → Linear.Einsum.Base.scatterᶠ (Raw s) φ v t ≡ Linear.Einsum.Base.scatterᶠ (Raw s) φ′ v′ t
scat-cong s {Z} {T} φ φ′ eφ ev t = ∑-cong≡ (Raw s) ⌜ Z ⌝ (λ z →
  cong₂ (λ a b → RawSemiring._*_ (Raw s) (SBase.δ (Raw s) ⌜ T ⌝ t a) b) (eφ z) (ev z))

-- The three generators that are a gather or a sum over fibres.
module _ s .(fl : True (isFloat s)) {Γ} (p : Γ ⇒ 𝟙) where

  lreduce-sem : ∀ {Z T} (g : Z I.⇒ⁱ T) →
                EvSem (lgen (inj₂ (inj₁ (LL.lreduce s g))) p)
                      (just (viaT s (tensor Z s) (tensor T s) fl (hL (scatterᵃ s (fromⁱ g)))))
  lreduce-sem {Z} {T} g =
    viaT-sem s (tensor Z s) (tensor T s) fl (hL (scatterᵃ s (fromⁱ g)))
      (LinR.combine s sumᶜ g) (inj₂ (inj₁ (LL.lreduce s g))) p
      (λ w w′ e → scat-cong s ⟦ fromⁱ g ⟧ᵃ I.⟦ g ⟧ (⟦⟧-fromⁱ g) e)
      (λ q u → refl)

  lscatter-sem : ∀ {Z T} (g : Z ⇒ᵃ T) →
                 EvSem (lgen (inj₂ (inj₁ (LL.lscatter s g))) p)
                       (just (viaT s (tensor Z s) (tensor T s) fl (hL (scatterᵃ s g))))
  lscatter-sem {Z} {T} g =
    viaT-sem s (tensor Z s) (tensor T s) fl (hL (scatterᵃ s g))
      (Linear.Einsum.Base.scatterᶠ (Raw s) ⟦ g ⟧ᵃ) (inj₂ (inj₁ (LL.lscatter s g))) p
      (λ w w′ e → scat-cong s ⟦ g ⟧ᵃ ⟦ g ⟧ᵃ (λ _ → refl) e)
      (λ q u → refl)

  lgather-sem : ∀ {Z T} (g : Z ⇒ᵃ T) →
                EvSem (lgen (inj₂ (inj₁ (LL.lgather s g))) p)
                      (just (viaT s (tensor T s) (tensor Z s) fl (hL (map s (g ∷ []) B.π₁) ∘ ⟨ id , ! ⟩)))
  lgather-sem {Z} {T} g =
    viaT-sem s (tensor T s) (tensor Z s) fl (hL (map s (g ∷ []) B.π₁) ∘ ⟨ id , ! ⟩)
      (λ w z → w (⟦ g ⟧ᵃ z)) (inj₂ (inj₁ (LL.lgather s g))) p
      (λ w w′ e z → e (⟦ g ⟧ᵃ z))
      (λ q u → refl)

-- The inputs of the mask's two maps, at one point.
gather2 : ∀ s {Z T} (g : Z I.⇒ⁱ T) x y z →
          LinR.gatherAll {s} (idᵃ Z ∷ fromⁱ g ∷ []) (x , y , lift U.tt) z
          ≡ (x z , y (I.⟦ g ⟧ z) , lift U.tt)
gather2 s {Z} g x y z = cong₂ _,_ (cong x (idᵃ-sem Z z)) (cong₂ _,_ (cong y (⟦⟧-fromⁱ g z)) refl)

gather4 : ∀ s {Z T} (g : Z I.⇒ⁱ T) x y v n z →
          LinR.gatherAll {s} (idᵃ Z ∷ fromⁱ g ∷ idᵃ Z ∷ fromⁱ g ∷ []) (x , y , v , n , lift U.tt) z
          ≡ (x z , y (I.⟦ g ⟧ z) , v z , n (I.⟦ g ⟧ z) , lift U.tt)
gather4 s {Z} g x y v n z =
  cong₂ _,_ (cong x (idᵃ-sem Z z))
    (cong₂ _,_ (cong y (⟦⟧-fromⁱ g z))
      (cong₂ _,_ (cong v (idᵃ-sem Z z)) (cong₂ _,_ (cong n (⟦⟧-fromⁱ g z)) refl)))

lmask-sem : ∀ s .(fl : True (isFloat s)) {Γ Z T} (g : Z I.⇒ⁱ T) (p : Γ ⇒ Tsr Z s × Tsr T s) →
            EvSem (lgen (inj₂ (inj₁ (LL.lmask s g))) p) (just (evMask s fl g p))
lmask-sem s fl {Γ} {Z} {T} g p x a u e =
  to-eq s (tensor Z s) fl (λ z →
    trans (cong (λ args → BodyR.⟦ maskᴮ s {Z} {T} {fl = fl} ⟧ args)
                (gather4 s g X Y (⟦ fromTanSc s (tensor Z s) fl ⟧ a) n z))
          (cong₂ (Sm._*_ s)
                 (cong (λ c → RealOps._÷_ ops s (RealOps._≥ᶜ_ ops s (X z) (Y (I.⟦ g ⟧ z)))
                                (RealOps._⊔_ ops s c (fromℕ s 1)))
                       (n≡ (I.⟦ g ⟧ z)))
                 (from-eq s (tensor Z s) fl e z)))
  where
  X = proj₁ (⟦ p ⟧ x)
  Y = proj₂ (⟦ p ⟧ x)
  ge : P Z → Car s
  ge z = BodyR.⟦ geᴮ s {Z} {T} {fl = fl} ⟧ (LinR.gatherAll (idᵃ Z ∷ fromⁱ g ∷ []) (X , Y , lift U.tt) z)
  n : P T → Car s
  n = Linear.Einsum.Base.scatterᶠ (Raw s) ⟦ fromⁱ g ⟧ᵃ ge
  n≡ : ∀ o → n o ≡ count s g X Y o
  n≡ = scat-cong s ⟦ fromⁱ g ⟧ᵃ I.⟦ g ⟧ (⟦⟧-fromⁱ g)
         (λ z → cong BodyR.⟦ geᴮ s {Z} {T} {fl = fl} ⟧ (gather2 s g X Y z))

------------------------------------------------------------------------
-- lmap: the tangent map of a body

-- The gathers of the appended inputs.
gather-L : ∀ {s Z Gs Fs} (gs : Maps Z Gs) (fs : Maps Z Fs) (a : ⟦ Ins Gs s ⟧ₒ) (b : ⟦ Ins Fs s ⟧ₒ) z →
           BodyR.⟦ L s Gs Fs ⟧ (LinR.gatherAll (gs ++ᵐ fs) (⟦ appendF s Gs Fs ⟧ (a , b)) z) ≡ LinR.gatherAll gs a z
gather-L []       fs _       b z = refl
gather-L (g ∷ gs) fs (x , a) b z = cong (x (⟦ g ⟧ᵃ z) ,_) (gather-L gs fs a b z)

gather-R : ∀ {s Z Gs Fs} (gs : Maps Z Gs) (fs : Maps Z Fs) (a : ⟦ Ins Gs s ⟧ₒ) (b : ⟦ Ins Fs s ⟧ₒ) z →
           BodyR.⟦ R s Gs Fs ⟧ (LinR.gatherAll (gs ++ᵐ fs) (⟦ appendF s Gs Fs ⟧ (a , b)) z) ≡ LinR.gatherAll fs b z
gather-R []       fs _       b z = refl
gather-R (g ∷ gs) fs (x , a) b z = gather-R gs fs a b z

-- The tangent inputs of a map, read through the maps.
tx-gather : ∀ s .(fl : True (isFloat s)) {Z Ss} (fs : Maps Z Ss)
            {a : ⟦ lobj (TanO (Ins Ss s)) ⟧ₒ} {u : Vec (TanO (Ins Ss s))} →
            Eq (TanO (Ins Ss s)) a u → ∀ z →
            LinR.gatherAll fs (⟦ fromTanI s Ss fl ⟧ a) z ≡ gatherT s fs u z
tx-gather s fl []       e z = refl
tx-gather s fl (f ∷ fs) {a₁ , a′} {u₁ , u′} (e₁ , e′) z =
  cong₂ _,_ (from-eq s _ fl e₁ (⟦ f ⟧ᵃ z)) (tx-gather s fl fs e′ z)

-- The scalar arguments of a body, as directions.
scArgs : ∀ s Ss → True (scO (Args Ss s))
scArgs s []       = U.tt
scArgs s (_ ∷ Ss) = &-intro {Data.Bool.Base.true} {scO (Args Ss s)} U.tt (scArgs s Ss)

toTanB-cv : ∀ s .(fl : True (isFloat s)) (x : Car s) →
            BodyR.⟦ toTanB s fl ⟧ x ≡ BES.cv (TanSig s (scalar s)) (toVec s (scalar s) x)
toTanB-cv f32   fl x = refl
toTanB-cv f64   fl x = refl
toTanB-cv i1    ()
toTanB-cv i32   ()
toTanB-cv i64   ()
toTanB-cv index ()

fromTanB-cv : ∀ s .(fl : True (isFloat s)) (w : Vec (TanSig s (scalar s))) →
              BodyR.⟦ fromTanB s fl ⟧ (BES.cv (TanSig s (scalar s)) w) ≡ fromVec s (scalar s) w
fromTanB-cv f32   fl w = refl
fromTanB-cv f64   fl w = refl
fromTanB-cv i1    ()
fromTanB-cv i32   ()
fromTanB-cv i64   ()
fromTanB-cv index ()

toTanA-cv : ∀ s .(fl : True (isFloat s)) Ss (xs : ⟦ Args Ss s ⟧ₒ) →
            BodyR.⟦ toTanA s Ss fl ⟧ xs ≡ BES.cv (TanO (Args Ss s)) (toVecA s Ss xs)
toTanA-cv s fl []       xs       = refl
toTanA-cv s fl (_ ∷ Ss) (x , xs) = cong₂ _,_ (toTanB-cv s fl x) (toTanA-cv s fl Ss xs)

relArgs : ∀ s .(fl : True (isFloat s)) Ss (xs : ⟦ Args Ss s ⟧ₒ) → BLink.Rel (Args Ss s) xs (toVecA s Ss xs)
relArgs s fl []       xs       = tt
relArgs s fl (_ ∷ Ss) (x , xs) = (λ fl′ → sym (fromVec-toVec s (scalar s) fl x)) , relArgs s fl Ss xs

-- The body of the emitted map computes the forward derivative.
body-ok : ∀ s .(fl : True (isFloat s)) Ss (b : Args Ss s B.⇒ S s) (args targs : ⟦ Args Ss s ⟧ₒ) →
          BodyR.⟦ tdBody s Ss fl b ⟧ (args , targs) ≡ FB.T b args targs
body-ok s fl Ss b args targs =
  trans (cong (BodyR.⟦ fromTanB s fl ⟧)
          (trans (cong (λ w → BodyR.⟦ BE.ev (BT.tan b) ⟧ (args , w)) (toTanA-cv s fl Ss targs))
                 (BES.ev-tan b (scArgs s Ss) args (toVecA s Ss targs))))
  (trans (fromTanB-cv s fl _)
         (sym (BLink.T-link b args targs (toVecA s Ss targs) (relArgs s fl Ss targs) fl)))

lmap-sem : ∀ s .(fl : True (isFloat s)) {Γ Z Ss} (fs : Maps Z Ss) (b : Args Ss s B.⇒ S s) (p : Γ ⇒ Ins Ss s) →
           EvSem (lgen (inj₂ (inj₁ (LL.lmap s fs b))) p) (just (evMap s fl fs b p))
lmap-sem s fl {Γ} {Z} {Ss} fs b p x a u e =
  to-eq s (tensor Z s) fl (λ z →
    trans (cong BodyR.⟦ tdBody s Ss fl b ⟧
            (cong₂ _,_ (gather-L fs fs (⟦ p ⟧ x) (⟦ fromTanI s Ss fl ⟧ a) z)
                       (gather-R fs fs (⟦ p ⟧ x) (⟦ fromTanI s Ss fl ⟧ a) z)))
    (trans (body-ok s fl Ss b _ _)
           (cong (FB.T b (LinR.gatherAll fs (⟦ p ⟧ x) z)) (tx-gather s fl fs e z))))

------------------------------------------------------------------------
-- ltrans: the weighted scatter

fromTanA-cv : ∀ s .(fl : True (isFloat s)) Ss (vv : Vec (TanO (Args Ss s))) →
              BodyR.⟦ fromTanA s Ss fl ⟧ (BES.cv (TanO (Args Ss s)) vv) ≡ fromVecA s Ss vv
fromTanA-cv s fl []       vv       = refl
fromTanA-cv s fl (_ ∷ Ss) (v , vv) = cong₂ _,_ (fromTanB-cv s fl v) (fromTanA-cv s fl Ss vv)

module Trans s .(fl : True (isFloat s)) {Γ Z Ss} (fs : Maps Z Ss) (b : Args Ss s B.⇒ S s)
             (p : Γ ⇒ Ins Ss s) (x : ⟦ Γ ⟧ₒ) (a : ⟦ lobj (TanO (Tsr Z s)) ⟧ₒ)
             (u : Vec (TanO (Tsr Z s))) (e : Eq (TanO (Tsr Z s)) a u) where

  inVal : ⟦ Ins (Ss ++ (Z ∷ [])) s ⟧ₒ
  inVal = ⟦ transInputs s fl p ⟧ (x , a)

  C : P Z → ⟦ Args Ss s ⟧ₒ
  C z = BodyR.⟦ transContrib s fl b ⟧ (LinR.gatherAll (fs ++ᵐ (idᵃ Z ∷ [])) inVal z)

  C-ok : ∀ z → C z ≡ contrib s Ss fs b (⟦ p ⟧ x) u z
  C-ok z =
    trans (cong BodyR.⟦ cotBody s Ss fl b ⟧
            (cong₂ _,_ (gather-L fs (idᵃ Z ∷ []) (⟦ p ⟧ x) (⟦ fromTanSc s (tensor Z s) fl ⟧ a , lift U.tt) z)
                       (cong proj₁ (gather-R fs (idᵃ Z ∷ []) (⟦ p ⟧ x) (⟦ fromTanSc s (tensor Z s) fl ⟧ a , lift U.tt) z))))
    (trans (cong BodyR.⟦ fromTanA s Ss fl ⟧
             (trans (cong (λ w → BodyR.⟦ BE.ev ((BT.tan b) ᵀˢ) ⟧ (LinR.gatherAll fs (⟦ p ⟧ x) z , w))
                       (toTanB-cv s fl _))
                    (BES.ev-tanᵀˢ b (scArgs s Ss) (LinR.gatherAll fs (⟦ p ⟧ x) z) _)))
    (trans (fromTanA-cv s fl Ss _)
           (cong (λ w → fromVecA s Ss (BSem.⟦ (BT.tan b) ᵀˢ ⟧ˡ (LinR.gatherAll fs (⟦ p ⟧ x) z) (toVec s (scalar s) w)))
                 (trans (cong (⟦ fromTanSc s (tensor Z s) fl ⟧ a) (idᵃ-sem Z z))
                        (from-eq s (tensor Z s) fl e z)))))

  go-sem : ∀ {Ss′} (fs′ : Maps Z Ss′) (sel : Args Ss s B.⇒ Args Ss′ s) (c : P Z → ⟦ Args Ss′ s ⟧ₒ) →
           (∀ z → BodyR.⟦ sel ⟧ (C z) ≡ c z) →
           Eq (TanO (Ins Ss′ s)) (⟦ toTanI s Ss′ fl ∘ transGo s fl fs b p fs′ sel ⟧ (x , a)) (scatterIns s fs′ c)
  go-sem []         sel c h = tt
  go-sem (f ∷ fs′)  sel c h =
    to-eq s _ fl (scat-cong s ⟦ f ⟧ᵃ ⟦ f ⟧ᵃ (λ _ → refl) (λ z → cong proj₁ (h z)))
    , go-sem fs′ (B.π₂ B.∘ sel) (λ z → proj₂ (c z)) (λ z → cong proj₂ (h z))

ltrans-sem : ∀ s .(fl : True (isFloat s)) {Γ Z Ss} (fs : Maps Z Ss) (b : Args Ss s B.⇒ S s) (p : Γ ⇒ Ins Ss s) →
             EvSem (lgen (inj₂ (inj₁ (LL.ltrans s fs b))) p) (just (evTrans s fl fs b p))
ltrans-sem s fl fs b p x a u e =
  Trans.go-sem s fl fs b p x a u e fs B.id _ (Trans.C-ok s fl fs b p x a u e)

-- The gather.
evI-sem : ∀ {P X Y Γ} (l : ΛI P X Y) (p : Γ ⇒ P) → EvSem (lgen (inj₂ (inj₂ l)) p) (evΛI l p)
evI-sem (lgatherIx f32 t n Y Z {w}) p x (u′ , _) (u , _) (e , _) = λ yz →
  e (FA.φ t n (proj₂ (⟦ p ⟧ x)) yz)
evI-sem (lgatherIx f64 t n Y Z {w}) p x (u′ , _) (u , _) (e , _) = λ yz →
  e (FA.φ t n (proj₂ (⟦ p ⟧ x)) yz)
evI-sem (lgatherIx i1 t n Y Z)      p x v′ v e = tt
evI-sem (lgatherIx i32 t n Y Z)     p x v′ v e = tt
evI-sem (lgatherIx i64 t n Y Z)     p x v′ v e = tt
evI-sem (lgatherIx index t n Y Z)   p x v′ v e = tt
evI-sem (lscatterIx f32 t n Y Z {w}) p x v′ v e =
  scat-cong f32 (FA.φ t n (proj₂ (⟦ p ⟧ x))) (FA.φ t n (proj₂ (⟦ p ⟧ x))) (λ _ → refl) e
  , eq-zero (TanO (Tsr Y t)) {𝟙} tt
evI-sem (lscatterIx f64 t n Y Z {w}) p x v′ v e =
  scat-cong f64 (FA.φ t n (proj₂ (⟦ p ⟧ x))) (FA.φ t n (proj₂ (⟦ p ⟧ x))) (λ _ → refl) e
  , eq-zero (TanO (Tsr Y t)) {𝟙} tt
evI-sem (lscatterIx i1 t n Y Z)     p x v′ v e = tt , eq-zero (TanO (Tsr Y t)) {𝟙} tt
evI-sem (lscatterIx i32 t n Y Z)    p x v′ v e = tt , eq-zero (TanO (Tsr Y t)) {𝟙} tt
evI-sem (lscatterIx i64 t n Y Z)    p x v′ v e = tt , eq-zero (TanO (Tsr Y t)) {𝟙} tt
evI-sem (lscatterIx index t n Y Z)  p x v′ v e = tt , eq-zero (TanO (Tsr Y t)) {𝟙} tt
evI-sem (lslice f32 lo m hi Z)      p x v′ v e = λ { (i , z) → e (sliceIx lo m hi i , z) }
evI-sem (lslice f64 lo m hi Z)      p x v′ v e = λ { (i , z) → e (sliceIx lo m hi i , z) }
evI-sem (lslice i1 lo m hi Z)       p x v′ v e = tt
evI-sem (lslice i32 lo m hi Z)      p x v′ v e = tt
evI-sem (lslice i64 lo m hi Z)      p x v′ v e = tt
evI-sem (lslice index lo m hi Z)    p x v′ v e = tt
evI-sem (lpad f32 lo m hi Z)        p x v′ v e =
  scat-cong f32 (λ { (i , z) → sliceIx lo m hi i , z }) (λ { (i , z) → sliceIx lo m hi i , z }) (λ _ → refl) e
evI-sem (lpad f64 lo m hi Z)        p x v′ v e =
  scat-cong f64 (λ { (i , z) → sliceIx lo m hi i , z }) (λ { (i , z) → sliceIx lo m hi i , z }) (λ _ → refl) e
evI-sem (lpad i1 lo m hi Z)         p x v′ v e = tt
evI-sem (lpad i32 lo m hi Z)        p x v′ v e = tt
evI-sem (lpad i64 lo m hi Z)        p x v′ v e = tt
evI-sem (lpad index lo m hi Z)      p x v′ v e = tt
evI-sem (lconcat f32 m n Z)         p x (u′ , w′) (u , w) (e₁ , e₂) = λ { (i , z) → pick (splitAt m i) z }
  where
    pick : (s′ : Fin m ⊎ Fin n) (z : P Z) → concatPick u′ w′ s′ z ≡ concatPick u w s′ z
    pick (inj₁ a) z = e₁ (a , z)
    pick (inj₂ b) z = e₂ (b , z)
evI-sem (lconcat f64 m n Z)         p x (u′ , w′) (u , w) (e₁ , e₂) = λ { (i , z) → pick (splitAt m i) z }
  where
    pick : (s′ : Fin m ⊎ Fin n) (z : P Z) → concatPick u′ w′ s′ z ≡ concatPick u w s′ z
    pick (inj₁ a) z = e₁ (a , z)
    pick (inj₂ b) z = e₂ (b , z)
evI-sem (lconcat i1 m n Z)          p x v′ v e = tt
evI-sem (lconcat i32 m n Z)         p x v′ v e = tt
evI-sem (lconcat i64 m n Z)         p x v′ v e = tt
evI-sem (lconcat index m n Z)       p x v′ v e = tt
evI-sem (lsplit f32 m n Z)          p x v′ v e =
  (λ { (a , z) → e (a ↑ˡ n , z) })
  , splitR f32 m n Z v′ v e
  where
    subst-zero : ∀ {a b} (eq : a ≡ b) → subst Fin (cong suc eq) Data.Fin.Base.zero ≡ Data.Fin.Base.zero
    subst-zero refl = refl
    subst-suc : ∀ {a b} (eq : a ≡ b) (x : Fin a) →
                subst Fin (cong suc eq) (Data.Fin.Base.suc x) ≡ Data.Fin.Base.suc (subst Fin eq x)
    subst-suc refl _ = refl
    ↑ˡ0-id : ∀ {k} (b : Fin k) → subst Fin (+-identityʳ k) (b ↑ˡ 0) ≡ b
    ↑ˡ0-id {suc _} Data.Fin.Base.zero    = subst-zero (+-identityʳ _)
    ↑ˡ0-id {suc _} (Data.Fin.Base.suc b) =
      trans (subst-suc (+-identityʳ _) (b ↑ˡ 0)) (cong Data.Fin.Base.suc (↑ˡ0-id b))
    splitR : ∀ s m n Z (v′ v : P (ι (m + n) ⊗ Z) → Car s) → (∀ p → v′ p ≡ v p) →
             ∀ bz → ⟦ subst (λ k → Tsr (ι (m + k) ⊗ Z) s ⇒ Tsr (ι n ⊗ Z) s) (+-identityʳ n)
                            (gen (inj₂ (inj₂ (Signature.Iota.slice s m n 0 Z)))) ⟧ v′ bz
                    ≡ v (m ↑ʳ proj₁ bz , proj₂ bz)
    splitR s m n Z v′ v e (b , z) =
      trans (go (+-identityʳ n) v′) (trans (cong (λ j → v′ (m ↑ʳ j , z)) (↑ˡ0-id b)) (e (m ↑ʳ b , z)))
      where
        go : ∀ {k} (eq : n + 0 ≡ k) (w : P (ι (m + k) ⊗ Z) → Car s) →
             ⟦ subst (λ j → Tsr (ι (m + j) ⊗ Z) s ⇒ Tsr (ι n ⊗ Z) s) eq
                     (gen (inj₂ (inj₂ (Signature.Iota.slice s m n 0 Z)))) ⟧ w (b , z)
             ≡ w (m ↑ʳ subst Fin eq (b ↑ˡ 0) , z)
        go refl w = refl
evI-sem (lsplit f64 m n Z)          p x v′ v e =
  (λ { (a , z) → e (a ↑ˡ n , z) })
  , splitR f64 m n Z v′ v e
  where
    subst-zero : ∀ {a b} (eq : a ≡ b) → subst Fin (cong suc eq) Data.Fin.Base.zero ≡ Data.Fin.Base.zero
    subst-zero refl = refl
    subst-suc : ∀ {a b} (eq : a ≡ b) (x : Fin a) →
                subst Fin (cong suc eq) (Data.Fin.Base.suc x) ≡ Data.Fin.Base.suc (subst Fin eq x)
    subst-suc refl _ = refl
    ↑ˡ0-id : ∀ {k} (b : Fin k) → subst Fin (+-identityʳ k) (b ↑ˡ 0) ≡ b
    ↑ˡ0-id {suc _} Data.Fin.Base.zero    = subst-zero (+-identityʳ _)
    ↑ˡ0-id {suc _} (Data.Fin.Base.suc b) =
      trans (subst-suc (+-identityʳ _) (b ↑ˡ 0)) (cong Data.Fin.Base.suc (↑ˡ0-id b))
    splitR : ∀ s m n Z (v′ v : P (ι (m + n) ⊗ Z) → Car s) → (∀ p → v′ p ≡ v p) →
             ∀ bz → ⟦ subst (λ k → Tsr (ι (m + k) ⊗ Z) s ⇒ Tsr (ι n ⊗ Z) s) (+-identityʳ n)
                            (gen (inj₂ (inj₂ (Signature.Iota.slice s m n 0 Z)))) ⟧ v′ bz
                    ≡ v (m ↑ʳ proj₁ bz , proj₂ bz)
    splitR s m n Z v′ v e (b , z) =
      trans (go (+-identityʳ n) v′) (trans (cong (λ j → v′ (m ↑ʳ j , z)) (↑ˡ0-id b)) (e (m ↑ʳ b , z)))
      where
        go : ∀ {k} (eq : n + 0 ≡ k) (w : P (ι (m + k) ⊗ Z) → Car s) →
             ⟦ subst (λ j → Tsr (ι (m + j) ⊗ Z) s ⇒ Tsr (ι n ⊗ Z) s) eq
                     (gen (inj₂ (inj₂ (Signature.Iota.slice s m n 0 Z)))) ⟧ w (b , z)
             ≡ w (m ↑ʳ subst Fin eq (b ↑ˡ 0) , z)
        go refl w = refl
evI-sem (lsplit i1 m n Z)           p x v′ v e = tt , tt
evI-sem (lsplit i32 m n Z)          p x v′ v e = tt , tt
evI-sem (lsplit i64 m n Z)          p x v′ v e = tt , tt
evI-sem (lsplit index m n Z)        p x v′ v e = tt , tt
evI-sem (lreshape f32 S T {eq})     p x v′ v e = λ t → e (reshapeIx S T eq t)
evI-sem (lreshape f64 S T {eq})     p x v′ v e = λ t → e (reshapeIx S T eq t)
evI-sem (lreshape i1 S T)           p x v′ v e = tt
evI-sem (lreshape i32 S T)          p x v′ v e = tt
evI-sem (lreshape i64 S T)          p x v′ v e = tt
evI-sem (lreshape index S T)        p x v′ v e = tt

-- At an integer type the tuple of directions is all zero objects.
intEq-i1 : ∀ Ss {a : ⟦ lobj (TanO (Ins Ss i1)) ⟧ₒ} {u : Vec (TanO (Ins Ss i1))} → Eq (TanO (Ins Ss i1)) a u
intEq-i1 []       = tt
intEq-i1 (_ ∷ Ss) = tt , intEq-i1 Ss

intEq-i32 : ∀ Ss {a : ⟦ lobj (TanO (Ins Ss i32)) ⟧ₒ} {u : Vec (TanO (Ins Ss i32))} → Eq (TanO (Ins Ss i32)) a u
intEq-i32 []       = tt
intEq-i32 (_ ∷ Ss) = tt , intEq-i32 Ss

intEq-i64 : ∀ Ss {a : ⟦ lobj (TanO (Ins Ss i64)) ⟧ₒ} {u : Vec (TanO (Ins Ss i64))} → Eq (TanO (Ins Ss i64)) a u
intEq-i64 []       = tt
intEq-i64 (_ ∷ Ss) = tt , intEq-i64 Ss

intEq-index : ∀ Ss {a : ⟦ lobj (TanO (Ins Ss index)) ⟧ₒ} {u : Vec (TanO (Ins Ss index))} → Eq (TanO (Ins Ss index)) a u
intEq-index []       = tt
intEq-index (_ ∷ Ss) = tt , intEq-index Ss

evL-sem : ∀ {P X Y Γ} (l : LL.ΛL P X Y) (p : Γ ⇒ P) → EvSem (lgen (inj₂ (inj₁ l)) p) (just (evΛL l p))
evL-sem (LL.lmap f32 fs b)     p = lmap-sem f32 _ fs b p
evL-sem (LL.lmap f64 fs b)     p = lmap-sem f64 _ fs b p
evL-sem (LL.lmap i1 fs b)      p = λ x v′ v e → tt
evL-sem (LL.lmap i32 fs b)     p = λ x v′ v e → tt
evL-sem (LL.lmap i64 fs b)     p = λ x v′ v e → tt
evL-sem (LL.lmap index fs b)   p = λ x v′ v e → tt
evL-sem (LL.ltrans f32 fs b)   p = ltrans-sem f32 _ fs b p
evL-sem (LL.ltrans f64 fs b)   p = ltrans-sem f64 _ fs b p
evL-sem (LL.ltrans i1 {Ss = Ss} fs b) p = λ x v′ v e → intEq-i1 Ss
evL-sem (LL.ltrans i32 {Ss = Ss} fs b) p = λ x v′ v e → intEq-i32 Ss
evL-sem (LL.ltrans i64 {Ss = Ss} fs b) p = λ x v′ v e → intEq-i64 Ss
evL-sem (LL.ltrans index {Ss = Ss} fs b) p = λ x v′ v e → intEq-index Ss
evL-sem (LL.lmask f32 g)       p = lmask-sem f32 _ g p
evL-sem (LL.lmask f64 g)       p = lmask-sem f64 _ g p
evL-sem (LL.lmask i1 g)        p = λ x v′ v e → tt
evL-sem (LL.lmask i32 g)       p = λ x v′ v e → tt
evL-sem (LL.lmask i64 g)       p = λ x v′ v e → tt
evL-sem (LL.lmask index g)     p = λ x v′ v e → tt
evL-sem (LL.lreduce f32 g)     p = lreduce-sem f32 _ p g
evL-sem (LL.lreduce f64 g)     p = lreduce-sem f64 _ p g
evL-sem (LL.lreduce i1 g)      p = λ x v′ v e → tt
evL-sem (LL.lreduce i32 g)     p = λ x v′ v e → tt
evL-sem (LL.lreduce i64 g)     p = λ x v′ v e → tt
evL-sem (LL.lreduce index g)   p = λ x v′ v e → tt
evL-sem (LL.lscatter f32 g)    p = lscatter-sem f32 _ p g
evL-sem (LL.lscatter f64 g)    p = lscatter-sem f64 _ p g
evL-sem (LL.lscatter i1 g)     p = λ x v′ v e → tt
evL-sem (LL.lscatter i32 g)    p = λ x v′ v e → tt
evL-sem (LL.lscatter i64 g)    p = λ x v′ v e → tt
evL-sem (LL.lscatter index g)  p = λ x v′ v e → tt
evL-sem (LL.lgather f32 g)     p = lgather-sem f32 _ p g
evL-sem (LL.lgather f64 g)     p = lgather-sem f64 _ p g
evL-sem (LL.lgather i1 g)      p = λ x v′ v e → tt
evL-sem (LL.lgather i32 g)     p = λ x v′ v e → tt
evL-sem (LL.lgather i64 g)     p = λ x v′ v e → tt
evL-sem (LL.lgather index g)   p = λ x v′ v e → tt

evΛ-sem : ∀ {P X Y Γ} (l : ΛF P X Y) (p : Γ ⇒ P) → EvSem (lgen l p) (evΛ l p)
evΛ-sem (inj₁ (inj₁ l)) p = evB-sem l p
evΛ-sem (inj₁ (inj₂ l)) p = evC-sem l p
evΛ-sem (inj₂ (inj₁ l)) p = evL-sem l p
evΛ-sem (inj₂ (inj₂ l)) p = evI-sem l p

------------------------------------------------------------------------
-- The structure

private
  comp-sem : ∀ {Γ X Y Z} {f : Lin Γ X Y} {g : Lin Γ Y Z} mf mg → EvSem f mf → EvSem g mg →
             EvSem (g ∘ˡ f) (mf >>= λ f′ → mg >>= λ g′ → just (g′ ∘ ⟨ π₁ , f′ ⟩))
  comp-sem nothing   mg       sf sg = tt
  comp-sem (just f′) nothing  sf sg = tt
  comp-sem (just f′) (just g′) sf sg = λ x v′ v e → sg x _ _ (sf x v′ v e)

  plus-sem : ∀ {Γ X Y} {f g : Lin Γ X Y} mf mg → EvSem f mf → EvSem g mg →
             EvSem (f +ˡ g) (mf >>= λ f′ → mg >>= λ g′ → just (plusO Y ∘ ⟨ f′ , g′ ⟩))
  plus-sem nothing   mg       sf sg = tt
  plus-sem (just f′) nothing  sf sg = tt
  plus-sem {Y = Y} (just f′) (just g′) sf sg =
    λ x v′ v e → eq-plus Y (sf x v′ v e) (sg x v′ v e)

  pair-sem : ∀ {Γ X Y Z} {f : Lin Γ X Y} {g : Lin Γ X Z} mf mg → EvSem f mf → EvSem g mg →
             EvSem ⟨ f , g ⟩ˡ (mf >>= λ f′ → mg >>= λ g′ → just ⟨ f′ , g′ ⟩)
  pair-sem nothing   mg       sf sg = tt
  pair-sem (just f′) nothing  sf sg = tt
  pair-sem (just f′) (just g′) sf sg = λ x v′ v e → sf x v′ v e , sg x v′ v e

  copair-sem : ∀ {Γ X Y Z} {f : Lin Γ X Z} {g : Lin Γ Y Z} mf mg → EvSem f mf → EvSem g mg →
               EvSem [ f , g ]ˡ (mf >>= λ f′ → mg >>= λ g′ →
                 just (plusO Z ∘ ⟨ f′ ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩ , g′ ∘ ⟨ π₁ , π₂ ∘ π₂ ⟩ ⟩))
  copair-sem nothing   mg       sf sg = tt
  copair-sem (just f′) nothing  sf sg = tt
  copair-sem {Z = Z} (just f′) (just g′) sf sg =
    λ { x (a′ , b′) (a , b) (e₁ , e₂) → eq-plus Z (sf x a′ a e₁) (sg x b′ b e₂) }

ev-sem : ∀ {Γ X Y} (t : Lin Γ X Y) → EvSem t (ev t)
ev-sem idˡ          = λ x v′ v e → e
ev-sem (g ∘ˡ f)     = comp-sem (ev f) (ev g) (ev-sem f) (ev-sem g)
ev-sem {Y = Y} 0ˡ   = λ x v′ v e → eq-zero Y {𝟙} tt
ev-sem (f +ˡ g)     = plus-sem (ev f) (ev g) (ev-sem f) (ev-sem g)
ev-sem π₁ˡ          = λ { x (a′ , b′) (a , b) (e₁ , e₂) → e₁ }
ev-sem π₂ˡ          = λ { x (a′ , b′) (a , b) (e₁ , e₂) → e₂ }
ev-sem ⟨ f , g ⟩ˡ   = pair-sem (ev f) (ev g) (ev-sem f) (ev-sem g)
ev-sem [ f , g ]ˡ   = copair-sem (ev f) (ev g) (ev-sem f) (ev-sem g)
ev-sem (lgen l p)   = evΛ-sem l p
