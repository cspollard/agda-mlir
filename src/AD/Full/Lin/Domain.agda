{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The domain of the linear part of forward mode, for Signature.Full
-- (ADPlan.md §0, finish line step 1a):
--
--   Def-tan : M.Def f x → DefL (tan f) x
--
-- and so the emitted reverse mode is the transpose of T on the domain
-- of the specification, the hypothesis the derivative theorems carry:
--
--   rev-adjoint-Def : Rᵉ f ≡ just r → M.Def f x →
--                     ⟨ ⟦ r ⟧ (x , b) , v ⟩ ≈ ⟨ b , T f x v ⟩
--
-- (AD.Full.Lin.EmitCorrect.rev-adjointᵉ asks for DefL (tan f) x.)
-- Body generators and the bodies of maps and map-reductions go through
-- AD.Body.Lin.Domain; the Body and Linalg linear generators keep their
-- domains under the embedding into Full (Syntax.Lin.SubstSem.embL-Def).
-- A cast between floats has the same condition in both (neither float
-- is s₀); every other generator's linear part has no condition.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Full.Lin.Domain {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Syntax.Ty
open import Signature.Real using (Body)
open import Signature.Cmp using (lt; cast; castable)
open import Data.Bool.Base using () renaming (T to True)
open import Signature.Linalg using (Linalg; map; reduce; mapReduce; scatterᵃ; sumᶜ; maxᶜ)
open import Signature.Iota using (iota; uitofpᵀ; scalarᵀ; gather; scatterAdd; slice; pad; concat; reshape)
open import Signature.Full using (Σ)
open import AD.Full.Lin
import AD.Body.Lin as BL
import AD.Linalg.Lin as LL
import AD.Body.Lin.Tangent as BT
import AD.Linalg.Lin.Tangent as LT
open import Syntax.Free Σ using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)
open import AD.Full.Lin.Emit using (Rᵉ)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; RefCC)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
import Signature.Real
import Signature.Linalg
module BodyR = Signature.Real.Reference Raw ops
module LinR  = Signature.Linalg.Reference Raw ops
import AD.Body.Lin.Domain Rs ops s₀ law as BD
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K)
  renaming (⟦_⟧ᴸ to ⟦_⟧ᴸᴮ; Defᴸ to Defᴸᴮ)
open import AD.Linalg.Lin.Semantics Rs ops s₀ law
  using () renaming (⟦_⟧ᴸ to ⟦_⟧ᴸᴸ; Defᴸ to Defᴸᴸ; module Sem to LSem)
open import AD.Full.Semantics Rs ops cops s₀ law using (Defᴳ; ⟦_⟧ᴳ; module M)
open import AD.Full.Lin.Adjoint Rs ops cops s₀ law using (module Sem; ⟦_⟧ᴸ; Defᴸ)
open import AD.Full.Lin.EmitCorrect Rs ops cops s₀ law using (rev-adjointᵉ)
import Syntax.Lin.SubstSem Body Σ BL.ΛB ΛF Emb.hB Emb.kB K space ⟦_⟧ᵀ as SB
import Syntax.Lin.SubstSem Linalg Σ LL.ΛL ΛF Emb.hL Emb.kL K space ⟦_⟧ᵀ as SL
open CommutativeMonoid K using (_≈_)
open M using (T)
open Interpret ⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧ᴹ)

------------------------------------------------------------------------
-- The Linalg generators

linD : ∀ {A B} (σ : Linalg A B) x → Defᴳ (inj₂ (inj₁ σ)) x → LSem.DefL (LT.Dᴸ σ) x
linD (map s fs b)                 xs d = λ z → BD.Def-tan b _ (d z)
linD (reduce s sumᶜ g)            x  d = tt
linD (reduce s maxᶜ g)            x  d = tt , tt
linD (mapReduce s sumᶜ fs g b)    xs d = (λ z → BD.Def-tan b _ (d z)) , tt
linD (mapReduce s maxᶜ fs g b)    xs d = ((λ z → BD.Def-tan b _ (d z)) , tt) , tt
linD (scatterᵃ s g)               x  d = tt

------------------------------------------------------------------------
-- Casts: castD is stuck until both scalar types are known

castDef : ∀ s t .{w : True (castable s t)} x → Defᴳ (inj₁ (inj₂ (cast s t {w}))) x →
          Sem.DefL (castD s t) x
castDef f32   f32   x d = tt
castDef f32   f64   x d = d
castDef f32   i1    x d = tt
castDef f32   i32   x d = tt
castDef f32   i64   x d = tt
castDef f32   index x d = tt
castDef f64   f32   x d = d
castDef f64   f64   x d = tt
castDef f64   i1    x d = tt
castDef f64   i32   x d = tt
castDef f64   i64   x d = tt
castDef f64   index x d = tt
castDef i1    t     x d = tt
castDef i32   t     x d = tt
castDef i64   t     x d = tt
castDef index t     x d = tt

------------------------------------------------------------------------
-- The generators of Full

Defᴳ-tan : ∀ {A B} (σ : Σ A B) (x : ⟦ A ⟧ₒ) → Defᴳ σ x → Sem.DefL (Dᴸ σ) x
Defᴳ-tan (inj₁ (inj₁ g)) x d =
  SB.embL-Def BodyR.⟦_⟧ᴳ ⟦_⟧ᴸᴮ Defᴸᴮ ⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ (λ _ _ → refl) (λ _ _ _ → refl)
    (λ _ _ e → e) (BT.Dᴸ g) x (BD.Defᴳ-tan g x d)
Defᴳ-tan (inj₁ (inj₂ (lt s)))              x d = tt
Defᴳ-tan (inj₁ (inj₂ (cast s t {w})))      x d = castDef s t {w} x d
Defᴳ-tan (inj₂ (inj₁ σ))                   x d =
  SL.embL-Def LinR.⟦_⟧ᴳ ⟦_⟧ᴸᴸ Defᴸᴸ ⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ (λ _ _ → refl) (λ _ _ _ → refl)
    (λ _ _ e → e) (LT.Dᴸ σ) x (linD σ x d)
Defᴳ-tan (inj₂ (inj₂ (iota s n)))          x d = tt
Defᴳ-tan (inj₂ (inj₂ (uitofpᵀ s t Z)))     x d = tt
Defᴳ-tan (inj₂ (inj₂ (scalarᵀ s)))         x d = tt
Defᴳ-tan (inj₂ (inj₂ (gather s t n Y Z)))  x d = tt
Defᴳ-tan (inj₂ (inj₂ (scatterAdd s t n Y Z))) x d = (tt , tt) , tt
Defᴳ-tan (inj₂ (inj₂ (slice s lo m hi Z)))    x d = tt
Defᴳ-tan (inj₂ (inj₂ (pad s lo m hi Z)))      x d = tt
Defᴳ-tan (inj₂ (inj₂ (concat s m n Z)))       x d = tt
Defᴳ-tan (inj₂ (inj₂ (reshape s S T)))        x d = tt

------------------------------------------------------------------------
-- Every morphism

Def-tan : ∀ {A B} (f : A ⇒ B) (x : ⟦ A ⟧ₒ) → M.Def f x → Sem.DefL (tan f) x
Def-tan id          x d         = tt
Def-tan (g ∘ f)     x (df , dg) =
  Def-tan f x df , Sem.reindex-Def f (tan g) x (Def-tan g _ dg)
Def-tan (gen σ)     x d         = Defᴳ-tan σ x d
Def-tan !           x d         = tt
Def-tan π₁          x d         = tt
Def-tan π₂          x d         = tt
Def-tan ⟨ f , g ⟩   x (df , dg) = Def-tan f x df , Def-tan g x dg

------------------------------------------------------------------------
-- The emitted reverse mode on the specification's domain

rev-adjoint-Def : ∀ {A B} (f : A ⇒ B) {r} → Rᵉ f ≡ just r →
  ∀ x b v → M.Def f x → M.dot A (⟦ r ⟧ᴹ (x , b)) v ≈ M.dot B b (T f x v)
rev-adjoint-Def f eq x b v d = rev-adjointᵉ f eq x b v (Def-tan f x d)
