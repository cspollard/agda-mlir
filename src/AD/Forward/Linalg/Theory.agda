{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forward AD preserves the theory of Linalg (LinalgTh): rewriting a
-- tensor program by its axioms does not change its derivative.
--
--   T-≈       f ≈ g in the quotient  ⊢  T f x v ≋ T g x v
--   D-≈       …  ⊢  ⟦ D f ⟧ ≋ ⟦ D g ⟧ on a value and tangent
--   T-fuse, T-mfuse    in particular for the two fusion passes
--
-- The content is T-sound, one case per axiom: fusion holds on the
-- nose, and mfusion because the split of the region's arguments (L, R)
-- and the concatenation of the inputs (append) are projections, so
-- they are their own tangents.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Forward.Linalg.Theory {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong; cong₂; trans)

import Linear.Index as I
open import Linear.Index.Affine using (⟦_⟧ᵃ)
open import Syntax.Ty
open import Signature.Arith using (S)
open import Signature.Real using (Body)
open import Signature.Linalg
open import Signature.Linalg.MapFuse.Base using (append; L; R; precomp; _++ᵐ_)
open import Signature.Linalg.Theory
import Syntax.Free Body as B
open import Syntax.Free Linalg hiding (Δ)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ)
import AD.Forward.Body Rs ops s₀ law as FB
module BR = Signature.Real.Reference Raw ops
module LR = Signature.Linalg.Reference Raw ops
open LR using (⟦_⟧; ⟦_⟧ₒ; ⟦_⟧ᴳ; gatherAll)
open import AD.Share Raw ops using (share-cong)
open import Signature.Linalg.Pointwise Raw ops
  using (Rᵗ; Rᵗ-eq; Eq; ≋-refl; gen-resp; combine-resp; gatherAll-resp)
open import Signature.Linalg.Theory.Sound Raw ops
  using (th-sound; resp-≈; gather-precomp; gather-L; gather-R)
import AD.Forward.Linalg Rs ops s₀ law as AFL
open AFL using (Tᴳ; D; Dᴳ; D-correct; ⟦_⟧ᵖ; resp-ᵖ)
import AD.Forward.CorrectRel {Linalg} {AFL.Σ′} ⟦_⟧ᵀ Rᵗ Rᵗ-eq as FR
open FR.Model ⟦_⟧ᴳ ⟦_⟧ᵖ resp-ᵖ Tᴳ Dᴳ using (zip)
  renaming (⟦_⟧′ to ⟦_⟧ˡ; Eq to Eqˡ; ≋-sym to ≋ˡ-sym; ≋-trans to ≋ˡ-trans)
import AD.Forward.Tangent {Linalg} ⟦_⟧ᵀ as Tan
open Tan.Model ⟦_⟧ᴳ Tᴳ using (T; module Preserve)
import AD.Forward Linalg AFL.Σ′ as Fwd
import Signature.Linalg.Fuse as Fuse
import Signature.Linalg.MapFuse as MapFuse
import Syntax.Free.Quotient

module Q = Syntax.Free.Quotient Linalg LinalgTh

private
  variable
    A B : Obj

------------------------------------------------------------------------
-- The generators' tangents respect ≋

Tᴳ-resp : ∀ (σ : Linalg A B) {x y v w} → Eq A x y → Eq A v w → Eq B (Tᴳ σ x v) (Tᴳ σ y w)
Tᴳ-resp (map s fs b)                 ex ev =
  λ z → cong₂ (FB.T b) (gatherAll-resp fs ex z) (gatherAll-resp fs ev z)
Tᴳ-resp (reduce s sumᶜ g)            ex ev = combine-resp s sumᶜ g ev
Tᴳ-resp (reduce s maxᶜ g {w})        ex ev =
  combine-resp s sumᶜ g (λ z → cong₂ (Semiring._*_ (Rs s))
    (share-cong s g ex (gen-resp (reduce s maxᶜ g {w}) ex) z) (ev z))
Tᴳ-resp (mapReduce s sumᶜ fs g b)    ex ev =
  combine-resp s sumᶜ g (λ z → cong₂ (FB.T b) (gatherAll-resp fs ex z) (gatherAll-resp fs ev z))
Tᴳ-resp (mapReduce s maxᶜ fs g b {w}) ex ev =
  combine-resp s sumᶜ g (λ z → cong₂ (Semiring._*_ (Rs s))
    (share-cong s g (λ z → cong BR.⟦ b ⟧ (gatherAll-resp fs ex z))
                               (gen-resp (mapReduce s maxᶜ fs g b {w}) ex) z)
    (cong₂ (FB.T b) (gatherAll-resp fs ex z) (gatherAll-resp fs ev z)))
Tᴳ-resp (scatterᵃ s g)               ex ev = gen-resp (scatterᵃ s g) ev

------------------------------------------------------------------------
-- Splitting and concatenating are linear

T-L : ∀ s Gs Fs x v → FB.T (L s Gs Fs) x v ≡ BR.⟦ L s Gs Fs ⟧ v
T-L s []       Fs x v = refl
T-L s (G ∷ Gs) Fs x v = cong (proj₁ v ,_) (T-L s Gs Fs (proj₂ x) (proj₂ v))

T-R : ∀ s Gs Fs x v → FB.T (R s Gs Fs) x v ≡ BR.⟦ R s Gs Fs ⟧ v
T-R s []       Fs x v = refl
T-R s (G ∷ Gs) Fs x v = T-R s Gs Fs (proj₂ x) (proj₂ v)

T-append : ∀ s Gs Fs x v → T (append s Gs Fs) x v ≡ ⟦ append s Gs Fs ⟧ v
T-append s []       Fs x v = refl
T-append s (G ∷ Gs) Fs ((_ , xs) , ys) ((v , vs) , ws) =
  cong (v ,_) (T-append s Gs Fs (xs , ys) (vs , ws))

------------------------------------------------------------------------
-- The axioms hold for tangents

T-sound : ∀ {A B} {f g : A ⇒ B} → LinalgTh f g → ∀ x v → Eq B (T f x v) (T g x v)
T-sound (fusion s sumᶜ fs g b)  x v = λ p → refl
T-sound (fusion s maxᶜ fs g b)  x v = λ p → refl
T-sound (mfusion {s} {Gs = Gs} {Fs} f (p , e) fs b₂ gs b₁ h rest) x v = λ z →
  let a  = ⟦ h ⟧ x    ; r  = ⟦ rest ⟧ x
      da = T h x v    ; dr = T rest x v
      args  = gatherAll (precomp gs p ++ᵐ fs) (⟦ append s Gs Fs ⟧ (a , r)) z
      dargs = gatherAll (precomp gs p ++ᵐ fs) (⟦ append s Gs Fs ⟧ (da , dr)) z
      -- the producer's arguments are read at f z
      at-f : ∀ (u : ⟦ Ins Gs s ⟧ₒ) → gatherAll (precomp gs p) u z ≡ gatherAll gs u (⟦ f ⟧ᵃ z)
      at-f u = trans (gather-precomp gs p u z) (cong (gatherAll gs u) (e z))
      eL  = trans (gather-L (precomp gs p) fs a r z)   (at-f a)
      eR  = gather-R (precomp gs p) fs a r z
      dL  = trans (gather-L (precomp gs p) fs da dr z) (at-f da)
      dR  = gather-R (precomp gs p) fs da dr z
      -- append is its own tangent
      ta  : T (append s Gs Fs) (a , r) (da , dr) ≡ ⟦ append s Gs Fs ⟧ (da , dr)
      ta  = T-append s Gs Fs (a , r) (da , dr)
      body = B._∘_ b₂ B.⟨ B._∘_ b₁ (L s Gs Fs) , R s Gs Fs ⟩
  in sym
       (trans (cong (λ u → FB.T body args
                             (gatherAll (precomp gs p ++ᵐ fs) u z)) ta)
              (cong₂ (FB.T b₂)
                 (cong₂ _,_ (cong BR.⟦ b₁ ⟧ eL) eR)
                 (cong₂ _,_ (cong₂ (FB.T b₁) eL (trans (T-L s Gs Fs args dargs) dL))
                            (trans (T-R s Gs Fs args dargs) dR))))

open Preserve Rᵗ Rᵗ-eq gen-resp Tᴳ-resp LinalgTh th-sound T-sound public using (T-resp; T-≈)

------------------------------------------------------------------------
-- The fusion passes keep the derivative

T-fuse : ∀ (f : A ⇒ B) x v → Eq B (T (Fuse.fuse f) x v) (T f x v)
T-fuse {A} f x v = T-≈ (Fuse.fuse-≈ f) (≋-refl A x) (≋-refl A v)

T-mfuse : ∀ (f : A ⇒ B) x v → Eq B (T (MapFuse.mfuse f) x v) (T f x v)
T-mfuse {A} f x v = T-≈ (MapFuse.mfuse-≈ f) (≋-refl A x) (≋-refl A v)

------------------------------------------------------------------------
-- The same for the forward program D f

zip-resp : ∀ A {x y v w} → Eq A x y → Eq A v w → Eqˡ (Fwd.Bun A) (zip A x v) (zip A y w)
zip-resp 𝟙       ex ev = _
zip-resp (‵ t)   ex ev = ex , ev
zip-resp (A × B) {_ , _} {_ , _} {_ , _} {_ , _} (ex , ex′) (ev , ev′) =
  zip-resp A ex ev , zip-resp B ex′ ev′

D-≈ : ∀ {f g : A ⇒ B} → f Q.≈ g → ∀ x v →
      Eqˡ (Fwd.Bun B) (⟦ D f ⟧ˡ (zip A x v)) (⟦ D g ⟧ˡ (zip A x v))
D-≈ {A} {B} {f} {g} e x v =
  ≋ˡ-trans (Fwd.Bun B) (D-correct f x v)
    (≋ˡ-trans (Fwd.Bun B)
      (zip-resp B (resp-≈ e (≋-refl A x)) (T-≈ e (≋-refl A x) (≋-refl A v)))
      (≋ˡ-sym (Fwd.Bun B) (D-correct g x v)))
