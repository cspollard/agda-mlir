{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Rewriting a tensor program by its theory (Signature.Full.Theory)
-- keeps its value, its forward derivative and its gradient.
--
--   resp-≈     f ≈ g in the quotient  ⊢  ⟦ f ⟧ ≋ ⟦ g ⟧
--   dot-fuseˢ  the fused derivative pairs as the unfused one (what grad runs)
--   T-≈        …  ⊢  T f x v ≋ T g x v
--   grad-≈     …  ⊢  the two reverse derivatives Rᵉ f and Rᵉ g pair the
--              same with every direction:  ⟨ r (x , b) , v ⟩ ≈ ⟨ r′ (x , b) , v ⟩
--   grad-fuse, grad-mfuse     in particular for the two fusion passes
--
-- grad-≈ is by adjointness (rev-adjoint-Def): both gradients are the
-- transpose of T.  It holds where both programs are defined (M.Def) and
-- have a reverse derivative.  It is a statement about the model, not
-- the floats: fusion reorders no sum here, but the emitted gradient of
-- the rewritten program need not be the same code.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Full.Theory {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Unit.Base using () renaming (tt to tt₀)
open import Data.Bool.Base using (_∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong; cong₂; trans)
  renaming (subst₂ to ≡-subst₂)

import Linear.Index as I
open import Data.Fin.Base using (Fin; splitAt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (suc; _+_)
open import Linear.Index using (P; ⌜_⌝; ι; _⊗_)
open import Linear.Sum.Base using (∑-cong≡; δ)
open import Linear.Index.Affine using (⟦_⟧ᵃ; _⇒ᵃ_; Proj)
import Linear.Einsum.Base
open import Syntax.Ty hiding (fst; snd)
open import Syntax.DecEq using (_≟ˢ_)
open import Signature.Arith using (S; add; mul; const; isFloat)
open import Signature.Real using (Body; sub; div; max; ge; exp; log; sqrt; sin; cos;
  tanh; log1p; expm1; absf; erf; floor; ceil; powf; atan2;
  xori; shrui; shli; remui; uitofp; select)
open import Signature.Cmp using (Cmp; lt; cast)
open import Signature.Linalg
open import Signature.Iota using (Iota; iota; uitofpᵀ; scalarᵀ; gather; scatterAdd; slice; pad; concat; reshape; sliceIx; reshapeIx; concatPick)
open import Signature.Linalg.MapFuse.Base using (append; precomp; _++ᵐ_; L; R)
open import Signature.Full using (Σ)
open import Signature.Full.Theory
import Syntax.Free Body as B
open import Syntax.Free Σ hiding (Δ; _≈_)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car; RefCC)
module BodyR = Signature.Real.Reference Raw ops
module LinR  = Signature.Linalg.Reference Raw ops
open LinR using (gatherAll)
import AD.Body.Semantics Rs ops s₀ law as BS
open import AD.Full.Semantics Rs ops cops s₀ law using (⟦_⟧ᴳ; Tᴳ; module M)
open import AD.Share Raw ops using (share-cong)
open import Signature.Linalg.Pointwise Raw ops
  using (Rᵗ; Rᵗ-eq; gen-resp; combine-resp; gatherAll-resp)
import Signature.Linalg.Pointwise Raw ops as LP
open import Signature.Linalg.Theory.Sound Raw ops using (gather-precomp; gather-L; gather-R)
import Syntax.Free.Relation Σ ⟦_⟧ᵀ as Rel
open Rel.Equality Rᵗ Rᵗ-eq using (Eq; ≋-refl; ≋-sym; ≋-trans)
import AD.Forward.Tangent {Σ} ⟦_⟧ᵀ as Tan
open Tan.Model ⟦_⟧ᴳ Tᴳ using (T; module Preserve)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open Interpret ⟦_⟧ᴳ using (⟦_⟧)
open import AD.Full.Lin.Emit using (Rᵉ)
open import AD.Full.Lin.Domain Rs ops cops s₀ law using (rev-adjoint-Def)
open import AD.Full.Lin.EmitCorrect Rs ops cops s₀ law using (dotF; dotF′)
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (K)
open CommutativeMonoid K using (_≈_; ∙-cong) renaming (refl to Krefl; sym to Ksym; trans to Ktrans)

private
  variable
    A C : Obj

------------------------------------------------------------------------
-- Scalar generators (bodies and comparisons): their inputs are scalars,
-- where ≋ is ≡

data Scalars : Obj → Set where
  none : Scalars 𝟙
  one  : ∀ {s} → Scalars (S s)
  two  : ∀ {s t} → Scalars (S s × S t)
  three : ∀ {s t u} → Scalars (S s × (S t × S u))

≋⇒≡ : Scalars A → ∀ {x y} → Eq A x y → x ≡ y
≋⇒≡ none e = refl
≋⇒≡ one  e = e
≋⇒≡ two {_ , _} {_ , _} (e , e′) = cong₂ _,_ e e′
≋⇒≡ three {_ , (_ , _)} {_ , (_ , _)} (e , (e′ , e″)) = cong₂ _,_ e (cong₂ _,_ e′ e″)

bodyIn : Body A C → Scalars A
bodyIn (inj₁ (add s))      = two
bodyIn (inj₁ (mul s))      = two
bodyIn (inj₁ (const s n))  = none
bodyIn (inj₂ (sub s))      = two
bodyIn (inj₂ (div s))      = two
bodyIn (inj₂ (max s))      = two
bodyIn (inj₂ (ge s))       = two
bodyIn (inj₂ (exp s))      = one
bodyIn (inj₂ (log s))      = one
bodyIn (inj₂ (sqrt s))     = one
bodyIn (inj₂ (sin s))      = one
bodyIn (inj₂ (cos s))      = one
bodyIn (inj₂ (tanh s))     = one
bodyIn (inj₂ (log1p s))    = one
bodyIn (inj₂ (expm1 s))    = one
bodyIn (inj₂ (absf s))     = one
bodyIn (inj₂ (erf s))      = one
bodyIn (inj₂ (floor s))    = one
bodyIn (inj₂ (ceil s))     = one
bodyIn (inj₂ (powf s))     = two
bodyIn (inj₂ (atan2 s))    = two
bodyIn (inj₂ (xori s))     = two
bodyIn (inj₂ (shrui s))    = two
bodyIn (inj₂ (shli s))     = two
bodyIn (inj₂ (remui s))    = two
bodyIn (inj₂ (uitofp s t)) = one
bodyIn (inj₂ (select s))   = three

bodyOut : Body A C → ∀ {x y} → x ≡ y → Eq C x y
bodyOut (inj₁ (add s))      e = e
bodyOut (inj₁ (mul s))      e = e
bodyOut (inj₁ (const s n))  e = e
bodyOut (inj₂ (sub s))      e = e
bodyOut (inj₂ (div s))      e = e
bodyOut (inj₂ (max s))      e = e
bodyOut (inj₂ (ge s))       e = e
bodyOut (inj₂ (exp s))      e = e
bodyOut (inj₂ (log s))      e = e
bodyOut (inj₂ (sqrt s))     e = e
bodyOut (inj₂ (sin s))      e = e
bodyOut (inj₂ (cos s))      e = e
bodyOut (inj₂ (tanh s))     e = e
bodyOut (inj₂ (log1p s))    e = e
bodyOut (inj₂ (expm1 s))    e = e
bodyOut (inj₂ (absf s))     e = e
bodyOut (inj₂ (erf s))      e = e
bodyOut (inj₂ (floor s))    e = e
bodyOut (inj₂ (ceil s))     e = e
bodyOut (inj₂ (powf s))     e = e
bodyOut (inj₂ (atan2 s))    e = e
bodyOut (inj₂ (xori s))     e = e
bodyOut (inj₂ (shrui s))    e = e
bodyOut (inj₂ (shli s))     e = e
bodyOut (inj₂ (remui s))    e = e
bodyOut (inj₂ (uitofp s t)) e = e
bodyOut (inj₂ (select s))   e = e

------------------------------------------------------------------------
-- ≋ is the same relation as in the linalg model (it does not depend on
-- the signature), but only by its recursion on the object

to : ∀ A {x y} → Eq A x y → LP.Eq A x y
to 𝟙       e = e
to (‵ t)   e = e
to (A × B) {_ , _} {_ , _} (e , e′) = to A e , to B e′

from : ∀ A {x y} → LP.Eq A x y → Eq A x y
from 𝟙       e = e
from (‵ t)   e = e
from (A × B) {_ , _} {_ , _} (e , e′) = from A e , from B e′

linResp : ∀ (g : Linalg A C) {x y} → Eq A x y → Eq C (LinR.⟦ g ⟧ᴳ x) (LinR.⟦ g ⟧ᴳ y)
linResp {A} {C} g e = from C (gen-resp g (to A e))

gathers : ∀ {s Z Ss} (fs : Maps Z Ss) {xs ys} → Eq (Ins Ss s) xs ys →
          ∀ z → gatherAll fs xs z ≡ gatherAll fs ys z
gathers {s} {Ss = Ss} fs e = gatherAll-resp fs (to (Ins Ss s) e)

------------------------------------------------------------------------
-- Every generator, and its tangent, respects ≋

respᴳ : ∀ (g : Σ A C) {x y} → Eq A x y → Eq C (⟦ g ⟧ᴳ x) (⟦ g ⟧ᴳ y)
respᴳ (inj₁ (inj₁ g))            ex = bodyOut g (cong BodyR.⟦ g ⟧ᴳ (≋⇒≡ (bodyIn g) ex))
respᴳ (inj₁ (inj₂ (lt s)))       {_ , _} {_ , _} (e , e′) = cong ⟦ inj₁ (inj₂ (lt s)) ⟧ᴳ (cong₂ _,_ e e′)
respᴳ (inj₁ (inj₂ (cast s t {p}))) ex = cong ⟦ inj₁ (inj₂ (cast s t {p})) ⟧ᴳ ex
respᴳ (lin g)                    ex = linResp g ex
respᴳ (inj₂ (inj₂ (iota s n)))        ex = λ _ → refl
respᴳ (inj₂ (inj₂ (uitofpᵀ s t Z)))   ex = λ p → cong (RealOps.bits ops .Signature.Real.BitOps.uitofpᵇ s t) (ex p)
respᴳ (inj₂ (inj₂ (scalarᵀ s)))       ex = λ _ → ex
respᴳ (inj₂ (inj₂ (gather s t n Y Z))) {_ , _} {x′ , _} (ex , ei) (y , z) =
  trans (ex _) (cong (λ k → x′ (Signature.Real.BitOps.clampᵇ (RealOps.bits ops) t n k , z)) (ei y))
respᴳ (inj₂ (inj₂ (scatterAdd s t n Y Z))) {_ , i} {_ , j} (ev , ei) k =
  ∑-cong≡ (Raw s) (⌜ Y ⊗ Z ⌝) λ { (y , z) →
    cong₂ (λ a b → Semiring._*_ (Rs s) (δ (Raw s) (⌜ ι (suc n) ⊗ Z ⌝) k a) b)
          (cong (λ c → Signature.Real.BitOps.clampᵇ (RealOps.bits ops) t n c , z) (ei y))
          (ev (y , z)) }
respᴳ (inj₂ (inj₂ (slice s lo m hi Z))) ex (i , z) = ex (sliceIx lo m hi i , z)
respᴳ (inj₂ (inj₂ (pad s lo m hi Z))) ex k =
  ∑-cong≡ (Raw s) (⌜ ι m ⊗ Z ⌝) (λ p → cong (Semiring._*_ (Rs s) _) (ex p))
respᴳ (inj₂ (inj₂ (concat s m n Z))) {x , y} {x′ , y′} (ex , ey) (i , z) = pick (splitAt m i)
  where
    pick : (s′ : Fin m ⊎ Fin n) → concatPick x y s′ z ≡ concatPick x′ y′ s′ z
    pick (inj₁ a) = ex (a , z)
    pick (inj₂ b) = ey (b , z)
respᴳ (inj₂ (inj₂ (reshape s S T {eq}))) ex t = ex (reshapeIx S T eq t)

Tᴳ-resp : ∀ (g : Σ A C) {x y v w} → Eq A x y → Eq A v w → Eq C (Tᴳ g x v) (Tᴳ g y w)
Tᴳ-resp (inj₁ (inj₁ g)) ex ev =
  bodyOut g (cong₂ (BS.Tᴳ g) (≋⇒≡ (bodyIn g) ex) (≋⇒≡ (bodyIn g) ev))
Tᴳ-resp (inj₁ (inj₂ (lt s)))     ex ev = refl
Tᴳ-resp (inj₁ (inj₂ (cast s t {p}))) {x} ex ev = cong (Tᴳ (inj₁ (inj₂ (cast s t {p}))) x) ev
Tᴳ-resp (lin (map s fs b))            ex ev = λ z → cong₂ (BS.M.T b) (gathers fs ex z) (gathers fs ev z)
Tᴳ-resp (lin (reduce s sumᶜ g {w}))   ex ev = linResp (reduce s sumᶜ g {w}) ev
Tᴳ-resp (lin (reduce s maxᶜ g {w}))   ex ev =
  combine-resp s sumᶜ g (λ z → cong₂ (Semiring._*_ (Rs s))
    (share-cong s g ex (linResp (reduce s maxᶜ g {w}) ex) z) (ev z))
Tᴳ-resp (lin (mapReduce s sumᶜ fs g b)) ex ev =
  combine-resp s sumᶜ g (λ z → cong₂ (BS.M.T b) (gathers fs ex z) (gathers fs ev z))
Tᴳ-resp (lin (mapReduce s maxᶜ fs g b {w})) ex ev =
  combine-resp s sumᶜ g (λ z → cong₂ (Semiring._*_ (Rs s))
    (share-cong s g (λ z → cong BodyR.⟦ b ⟧ (gathers fs ex z))
                               (linResp (mapReduce s maxᶜ fs g b {w}) ex) z)
    (cong₂ (BS.M.T b) (gathers fs ex z) (gathers fs ev z)))
Tᴳ-resp (lin (scatterᵃ s g))          ex ev = linResp (scatterᵃ s g) ev
Tᴳ-resp (inj₂ (inj₂ (iota s n)))      ex ev = λ _ → refl
Tᴳ-resp (inj₂ (inj₂ (uitofpᵀ s t Z))) ex ev = λ _ → refl
Tᴳ-resp (inj₂ (inj₂ (scalarᵀ s)))     ex ev = λ _ → refl
Tᴳ-resp (inj₂ (inj₂ (gather s t n Y Z))) {_ , i} {_ , j} {_ , _} {w′ , _} (ex , ei) (ev , _) (y , z) =
  trans (ev _) (cong (λ k → w′ (Signature.Real.BitOps.clampᵇ (RealOps.bits ops) t n k , z)) (ei y))
Tᴳ-resp (inj₂ (inj₂ (scatterAdd s t n Y Z))) {_ , i} {_ , j} (ex , ei) (ev , _) k =
  ∑-cong≡ (Raw s) (⌜ Y ⊗ Z ⌝) λ { (y , z) →
    cong₂ (λ a b → Semiring._*_ (Rs s) (δ (Raw s) (⌜ ι (suc n) ⊗ Z ⌝) k a) b)
          (cong (λ c → Signature.Real.BitOps.clampᵇ (RealOps.bits ops) t n c , z) (ei y))
          (ev (y , z)) }
Tᴳ-resp (inj₂ (inj₂ (slice s lo m hi Z))) _ ev (i , z) = ev (sliceIx lo m hi i , z)
Tᴳ-resp (inj₂ (inj₂ (pad s lo m hi Z))) _ ev k =
  ∑-cong≡ (Raw s) (⌜ ι m ⊗ Z ⌝) (λ p → cong (Semiring._*_ (Rs s) _) (ev p))
Tᴳ-resp (inj₂ (inj₂ (concat s m n Z))) {_} {_} {v , w} {v′ , w′} _ (ev , ew) (i , z) = pick (splitAt m i)
  where
    pick : (s′ : Fin m ⊎ Fin n) → concatPick v w s′ z ≡ concatPick v′ w′ s′ z
    pick (inj₁ a) = ev (a , z)
    pick (inj₂ b) = ew (b , z)
Tᴳ-resp (inj₂ (inj₂ (reshape s S T {eq}))) _ ev t = ev (reshapeIx S T eq t)

open Rel.Resp Rᵗ Rᵗ-eq ⟦_⟧ᴳ respᴳ using (resp; module Over)

------------------------------------------------------------------------
-- The axioms hold for values

append-eq : ∀ s Gs Fs w → ⟦ appendᶠ s Gs Fs ⟧ w ≡ LinR.⟦ append s Gs Fs ⟧ w
append-eq s []       Fs w = refl
append-eq s (G ∷ Gs) Fs ((a , as) , bs) = cong (a ,_) (append-eq s Gs Fs (as , bs))

------------------------------------------------------------------------
-- Derivatives of the fused inputs (as AD.Forward.Linalg.Theory)

T-L : ∀ s Gs Fs x v → BS.M.T (L s Gs Fs) x v ≡ BodyR.⟦ L s Gs Fs ⟧ v
T-L s []       Fs x v = refl
T-L s (G ∷ Gs) Fs x v = cong (proj₁ v ,_) (T-L s Gs Fs (proj₂ x) (proj₂ v))

T-R : ∀ s Gs Fs x v → BS.M.T (R s Gs Fs) x v ≡ BodyR.⟦ R s Gs Fs ⟧ v
T-R s []       Fs x v = refl
T-R s (G ∷ Gs) Fs x v = T-R s Gs Fs (proj₂ x) (proj₂ v)

T-append : ∀ s Gs Fs x v → T (appendᶠ s Gs Fs) x v ≡ ⟦ appendᶠ s Gs Fs ⟧ v
T-append s []       Fs x v = refl
T-append s (G ∷ Gs) Fs ((_ , xs) , ys) ((v , vs) , ws) =
  cong (v ,_) (T-append s Gs Fs (xs , ys) (vs , ws))

------------------------------------------------------------------------
-- A producer at one argument of a consumer (mfusion, rfusion)

-- A tensor tuple, one of its entries, and the others.
data Plugged {X s Z₁ Ts} : ∀ {Ss Fs} → Around X s Z₁ Ts Ss Fs →
                           ⟦ Ins Ss s ⟧ₒ → ⟦ Tsr Z₁ s ⟧ₒ → ⟦ Ins Fs s ⟧ₒ → Set c where
  here  : ∀ {t os} → Plugged here (t , os) t os
  there : ∀ {Z Ss Fs y} {a : Around X s Z₁ Ts Ss Fs} {u : ⟦ Tsr Z s ⟧ₒ} {us t os} →
          Plugged a us t os → Plugged (there y a) (u , us) t (u , os)

plugged-val : ∀ {s Z₁ Ts Ss Fs} (a : Around A s Z₁ Ts Ss Fs) p rest w →
              Plugged a (⟦ plug a p rest ⟧ w) (⟦ p ⟧ w) (⟦ others a rest ⟧ w)
plugged-val here        p rest w = here
plugged-val (there y a) p rest w = there (plugged-val a p rest w)

plugged-T : ∀ {s Z₁ Ts Ss Fs} (a : Around A s Z₁ Ts Ss Fs) p rest x v →
            Plugged a (T (plug a p rest) x v) (T p x v) (T (others a rest) x v)
plugged-T here        p rest x v = here
plugged-T (there y a) p rest x v = there (plugged-T a p rest x v)

-- The same insertion on a body's scalar arguments.
insᵛ : ∀ {s Z₁ Ts Ss Fs} (a : Around A s Z₁ Ts Ss Fs) →
       ⟦ S s ⟧ₒ → ⟦ Args Fs s ⟧ₒ → ⟦ Args Ss s ⟧ₒ
insᵛ here        u r       = u , r
insᵛ (there _ a) u (m , r) = m , insᵛ a u r

plugᴮ-val : ∀ {s Z₁ Ts Ss Fs Y} (a : Around A s Z₁ Ts Ss Fs) (U : Y B.⇒ S s) (R′ : Y B.⇒ Args Fs s) q →
            BodyR.⟦ plugᴮ a U R′ ⟧ q ≡ insᵛ a (BodyR.⟦ U ⟧ q) (BodyR.⟦ R′ ⟧ q)
plugᴮ-val here        U R′ q = refl
plugᴮ-val (there y a) U R′ q = cong (_ ,_) (plugᴮ-val a U (B.π₂ B.∘ R′) q)

plugᴮ-T : ∀ {s Z₁ Ts Ss Fs Y} (a : Around A s Z₁ Ts Ss Fs) (U : Y B.⇒ S s) (R′ : Y B.⇒ Args Fs s) q dq →
          BS.M.T (plugᴮ a U R′) q dq ≡ insᵛ a (BS.M.T U q dq) (BS.M.T R′ q dq)
plugᴮ-T here        U R′ q dq = refl
plugᴮ-T (there y a) U R′ q dq = cong (_ ,_) (plugᴮ-T a U (B.π₂ B.∘ R′) q dq)

-- Reading the consumer's arguments: the produced one at f z.
gather-plugged : ∀ {s Z₁ Z₂ Ts Ss Fs} {a : Around A s Z₁ Ts Ss Fs} {us t os}
                 (f : Z₂ ⇒ᵃ Z₁) (fs : Maps Z₂ Fs) → Plugged a us t os → ∀ z →
                 insᵛ a (t (⟦ f ⟧ᵃ z)) (gatherAll fs os z) ≡ gatherAll (insᵐ a f fs) us z
gather-plugged f fs       here      z = refl
gather-plugged f (m ∷ fs) (there p) z = cong (_ ,_) (gather-plugged f fs p z)

module Fused {s Z₁ Z₂ X Gs Ts Ss Fs} (a : Around X s Z₁ Ts Ss Fs) (f : Z₂ ⇒ᵃ Z₁) (pr : Proj f)
             (fs : Maps Z₂ Fs) (gs : Maps Z₁ Gs) (b₁ : Args Gs s B.⇒ S s)
             (h : X ⇒ Ins Gs s) (rest : X ⇒ Ins Ts s) where

  private
    p    = proj₁ pr
    maps = precomp gs p ++ᵐ fs
    made = gen (lin (map s gs b₁)) ∘ h
    U    = b₁ B.∘ L s Gs Fs
    R′   = R s Gs Fs

    -- the producer's arguments are read at f z
    at-f : ∀ (u : ⟦ Ins Gs s ⟧ₒ) z → gatherAll (precomp gs p) u z ≡ gatherAll gs u (⟦ f ⟧ᵃ z)
    at-f u z = trans (gather-precomp gs p u z) (cong (gatherAll gs u) (proj₂ pr z))

    pick : ∀ u u′ z → gatherAll maps (⟦ appendᶠ s Gs Fs ⟧ (u , u′)) z
                      ≡ gatherAll maps (LinR.⟦ append s Gs Fs ⟧ (u , u′)) z
    pick u u′ z = cong (λ w → gatherAll maps w z) (append-eq s Gs Fs (u , u′))

    eL : ∀ u u′ z → BodyR.⟦ L s Gs Fs ⟧ (gatherAll maps (⟦ appendᶠ s Gs Fs ⟧ (u , u′)) z)
                    ≡ gatherAll gs u (⟦ f ⟧ᵃ z)
    eL u u′ z = trans (cong BodyR.⟦ L s Gs Fs ⟧ (pick u u′ z))
                      (trans (gather-L (precomp gs p) fs u u′ z) (at-f u z))

    eR : ∀ u u′ z → BodyR.⟦ R′ ⟧ (gatherAll maps (⟦ appendᶠ s Gs Fs ⟧ (u , u′)) z)
                    ≡ gatherAll fs u′ z
    eR u u′ z = trans (cong BodyR.⟦ R′ ⟧ (pick u u′ z)) (gather-R (precomp gs p) fs u u′ z)

    args : ⟦ X ⟧ₒ → P Z₂ → ⟦ Args (Gs ++ Fs) s ⟧ₒ
    args y z = gatherAll maps (⟦ fusedⁱ a h rest ⟧ y) z

  -- the values the consumer's body reads
  val : ∀ y z → BodyR.⟦ plugᴮ a U R′ ⟧ (args y z)
                ≡ gatherAll (insᵐ a f fs) (⟦ plug a made rest ⟧ y) z
  val y z =
    trans (plugᴮ-val a U R′ (args y z))
      (trans (cong₂ (insᵛ a) (cong BodyR.⟦ b₁ ⟧ (eL (⟦ h ⟧ y) (⟦ others a rest ⟧ y) z))
                             (eR (⟦ h ⟧ y) (⟦ others a rest ⟧ y) z))
             (gather-plugged f fs (plugged-val a made rest y) z))

  -- and their tangents
  tan : ∀ x v z →
        BS.M.T (plugᴮ a U R′) (args x z) (gatherAll maps (T (fusedⁱ a h rest) x v) z)
        ≡ gatherAll (insᵐ a f fs) (T (plug a made rest) x v) z
  tan x v z =
    trans (cong (λ u → BS.M.T (plugᴮ a U R′) (args x z) (gatherAll maps u z))
                (T-append s Gs Fs (⟦ h ⟧ x , ⟦ others a rest ⟧ x) (T h x v , T (others a rest) x v)))
      (trans (plugᴮ-T a U R′ (args x z) dargs)
        (trans (cong₂ (insᵛ a)
                  (cong₂ (BS.M.T b₁) (eL (⟦ h ⟧ x) (⟦ others a rest ⟧ x) z)
                     (trans (T-L s Gs Fs (args x z) dargs)
                            (trans (cong BodyR.⟦ L s Gs Fs ⟧ (pick (T h x v) (T (others a rest) x v) z))
                                   (trans (gather-L (precomp gs p) fs (T h x v) (T (others a rest) x v) z)
                                          (at-f (T h x v) z)))))
                  (trans (T-R s Gs Fs (args x z) dargs)
                         (trans (cong BodyR.⟦ R′ ⟧ (pick (T h x v) (T (others a rest) x v) z))
                                (gather-R (precomp gs p) fs (T h x v) (T (others a rest) x v) z))))
               (gather-plugged f fs (plugged-T a made rest x v) z)))
    where
    dargs = gatherAll maps (⟦ appendᶠ s Gs Fs ⟧ (T h x v , T (others a rest) x v)) z

------------------------------------------------------------------------
-- The axioms hold for values

sound : ∀ {f g : A ⇒ C} → FullTh f g → ∀ {x y} → Eq A x y → Eq C (⟦ f ⟧ x) (⟦ g ⟧ y)
sound (fusion s k fs g b {v} {w}) ex = linResp (mapReduce s k fs g b {w}) ex
sound {C = C} (sfusion s {Z} fs g pr b) {x} {y} ex =
  ≋-trans C (resp (gen (lin (scatterᵃ s g)) ∘ gen (lin (map s fs b))) ex)
    (λ t → ∑-cong≡ (Raw s) ⌜ Z ⌝ (λ z → cong (λ k → Semiring._*_ (Rs s) (δ (Raw s) _ t k) _)
                                             (sym (proj₂ pr z))))
sound {C = C} (mfusion {s} a f pr fs b₂ gs b₁ h rest) {x} {y} ex =
  ≋-trans C (resp (gen (lin (map s (insᵐ a f fs) b₂)) ∘ plug a (gen (lin (map s gs b₁)) ∘ h) rest) ex)
    (λ z → sym (cong BodyR.⟦ b₂ ⟧ (Fused.val a f pr fs gs b₁ h rest y z)))
sound {C = C} (rfusion {s} {k} a f pr fs g b₂ gs b₁ h rest {v}) {x} {y} ex =
  ≋-trans C (resp (gen (lin (mapReduce s k (insᵐ a f fs) g b₂ {v}))
                   ∘ plug a (gen (lin (map s gs b₁)) ∘ h) rest) ex)
    (combine-resp s k g (λ z → sym (cong BodyR.⟦ b₂ ⟧ (Fused.val a f pr fs gs b₁ h rest y z))))

------------------------------------------------------------------------
-- The axioms hold for tangents

T-sound : ∀ {f g : A ⇒ C} → FullTh f g → ∀ x v → Eq C (T f x v) (T g x v)
T-sound (fusion s sumᶜ fs g b)  x v = λ p → refl
T-sound (fusion s maxᶜ fs g b)  x v = λ p → refl
T-sound (sfusion s {Z} fs g pr b) x v = λ t →
  ∑-cong≡ (Raw s) ⌜ Z ⌝ (λ z → cong (λ k → Semiring._*_ (Rs s) (δ (Raw s) _ t k) _) (sym (proj₂ pr z)))
T-sound (mfusion a f pr fs b₂ gs b₁ h rest) x v = λ z →
  sym (cong₂ (BS.M.T b₂) (F.val x z) (F.tan x v z))
  where module F = Fused a f pr fs gs b₁ h rest
T-sound (rfusion {s} {sumᶜ} a f pr fs g b₂ gs b₁ h rest) x v =
  combine-resp s sumᶜ g (λ z → sym (cong₂ (BS.M.T b₂) (F.val x z) (F.tan x v z)))
  where module F = Fused a f pr fs gs b₁ h rest
T-sound {A = A} (rfusion {s} {maxᶜ} a f pr fs g b₂ gs b₁ h rest {v} {w}) x dx =
  combine-resp s sumᶜ g (λ z → sym (cong₂ (Semiring._*_ (Rs s))
    (sym (share-cong s g (λ z → sym (cong BodyR.⟦ b₂ ⟧ (F.val x z))) same z))
    (cong₂ (BS.M.T b₂) (F.val x z) (F.tan x dx z))))
  where
  module F = Fused a f pr fs gs b₁ h rest
  -- the maximum compared with is the same for both
  same = sound (rfusion {s = s} {k = maxᶜ} a f pr fs g b₂ gs b₁ h rest {v} {w}) (≋-refl A x)

open Preserve Rᵗ Rᵗ-eq respᴳ Tᴳ-resp FullTh sound T-sound public using (T-≈)
open Over FullTh sound public using (resp-≈)

------------------------------------------------------------------------
-- The gradient

-- M.T, the derivative the adjointness theorem speaks of, is T.
T≡ : ∀ (f : A ⇒ C) x v → M.T f x v ≡ T f x v
T≡ id        x v = refl
T≡ (g ∘ f)   x v = trans (cong (M.T g (⟦ f ⟧ x)) (T≡ f x v)) (T≡ g (⟦ f ⟧ x) (T f x v))
T≡ (gen σ)   x v = refl
T≡ !         x v = refl
T≡ π₁        x v = refl
T≡ π₂        x v = refl
T≡ ⟨ f , g ⟩ x v = cong₂ _,_ (T≡ f x v) (T≡ g x v)

-- The pairing respects ≋.
dot-≋ : ∀ A b {y z} → Eq A y z → M.dot A b y ≈ M.dot A b z
dot-≋ 𝟙       b e = Krefl
dot-≋ (‵ t)   b {y} {z} e = Ktrans (dotF′ t b y z e) (Ksym (dotF′ t b z z (≋-refl (‵ t) z)))
dot-≋ (A × B) (b , b′) {_ , _} {_ , _} (e , e′) = ∙-cong (dot-≋ A b e) (dot-≋ B b′ e′)

module Qf = Signature.Full.Theory.Q

grad-≈ : ∀ {f g : A ⇒ C} → f Qf.≈ g → ∀ {r r′} → Rᵉ f ≡ just r → Rᵉ g ≡ just r′ →
         ∀ x b v → M.Def f x → M.Def g x →
         M.dot A (⟦ r ⟧ (x , b)) v ≈ M.dot A (⟦ r′ ⟧ (x , b)) v
grad-≈ {A} {C} {f} {g} eq ef eg x b v df dg =
  Ktrans (rev-adjoint-Def f ef x b v df)
    (Ktrans (dot-≋ C b same) (Ksym (rev-adjoint-Def g eg x b v dg)))
  where
  same : Eq C (M.T f x v) (M.T g x v)
  same = ≡-subst₂ (Eq C) (sym (T≡ f x v)) (sym (T≡ g x v)) (T-≈ eq (≋-refl A x) (≋-refl A v))

grad-fuse : ∀ (f : A ⇒ C) {r r′} → Rᵉ (fuse f) ≡ just r → Rᵉ f ≡ just r′ →
            ∀ x b v → M.Def (fuse f) x → M.Def f x →
            M.dot A (⟦ r ⟧ (x , b)) v ≈ M.dot A (⟦ r′ ⟧ (x , b)) v
grad-fuse f = grad-≈ (fuse-≈ f)

grad-mfuse : ∀ (f : A ⇒ C) {r r′} → Rᵉ (mfuse f) ≡ just r → Rᵉ f ≡ just r′ →
             ∀ x b v → M.Def (mfuse f) x → M.Def f x →
             M.dot A (⟦ r ⟧ (x , b)) v ≈ M.dot A (⟦ r′ ⟧ (x , b)) v
grad-mfuse f = grad-≈ (mfuse-≈ f)

------------------------------------------------------------------------
-- Fusing the derivative (what `grad` runs, AD.Select): the fused
-- program has the same value, so it pairs the same with every
-- direction, and rev-adjoint-Def holds of it as of the unfused one.

dot-≋ˡ : ∀ A v {y z} → Eq A y z → M.dot A y v ≈ M.dot A z v
dot-≋ˡ 𝟙       v e = Krefl
dot-≋ˡ (‵ t)   v {y} {z} e = Ktrans (dotF t y z v e) (Ksym (dotF t z z v (≋-refl (‵ t) z)))
dot-≋ˡ (A × B) (v , v′) {_ , _} {_ , _} (e , e′) = ∙-cong (dot-≋ˡ A v e) (dot-≋ˡ B v′ e′)

dot-fuseˢ : ∀ {X} (r : X ⇒ A) x v → M.dot A (⟦ fuseˢ r ⟧ x) v ≈ M.dot A (⟦ r ⟧ x) v
dot-fuseˢ {A} {X} r x v = dot-≋ˡ A v (resp-≈ (fuseˢ-≈ r) (≋-refl X x))
