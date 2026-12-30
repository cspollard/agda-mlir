{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The semantic specification of the full signature (Signature.Full:
-- scalar bodies, comparisons and casts, linalg, iota), in every lawful
-- model (Semantics.Lawful.LawfulReal at a float type s₀): the reference
-- semantics ⟦_⟧ᴳ, the inner product, the forward derivative Tᴳ and the
-- domains Defᴳ of each generator.  No proof about a reverse mode
-- (AD.Full.Deriv) is here; the linear fibre language's
-- proofs (AD.Full.Lin.*) are stated against this module.
--
-- As in AD.Body.Semantics, the inner product of two s₀ values is their
-- product and every other scalar type is constant (inner product 0); on
-- a tensor of s₀ it is the sum over positions of the products.
--
-- Derivatives (the specification T), at x along v:
--   Body generators    those of AD.Body.Semantics
--   lt                 0
--   cast s t           cast v between floats, else 0
--   iota, uitofpᵀ      0
--   scalarᵀ            0 (integers only)
--   gather             the same gather of the tangent
--   map fs b           z ↦ T b (args z) (tangent args z)
--   reduce sum g       the same reduction of the tangent
--   mapReduce sum      the same reduction of the body's tangent
--   scatterᵃ g         the same scatter of the tangent
--   max reductions     the sum over the fibre of g of [b(args z) ≥ y(g z)]
--                      times the (body's) tangent, y the max
-- Domains (Def): linalg map and mapReduce need the body's domain at every
-- iteration point; a cast between two floats needs that neither be s₀ (a
-- cast between different float types has no tangent in a model with a
-- single inner product, at s₀); else trivial.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Full.Semantics {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Bool.Base using (Bool; true; false; _∧_) renaming (T to True)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧ₚ_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Level using (Lift)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import Syntax.Ty using (Ty; scalar; tensor; Obj; 𝟙; ‵_; _×_; i1)
open import Syntax.DecEq using (_≟ˢ_)
import Linear.Index as I
open import Linear.Index using (Prod; P; ⌜_⌝; _⇒ⁱ_)
open import Linear.Index.Affine using (_⇒ᵃ_; ⟦_⟧ᵃ)
open import Signature.Arith using (S; add; mul; const; isFloat)
open import Signature.Real using (Body)
open import Signature.Cmp using (Cmp; lt; cast; castable)
open import Signature.Linalg
open import Data.Fin.Base using (splitAt)
open import Signature.Iota using (Iota; iota; uitofpᵀ; scalarᵀ; gather; scatterAdd; slice; pad; concat; reshape; sliceIx; reshapeIx; concatPick)
open import Signature.Full using (Σ)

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
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (Gens; ⟦_⟧ₒ; module Interpret)
import Linear.Einsum.Base

import AD.Body.Semantics Rs ops s₀ law as BS
import AD.Model {Σ} (Rs s₀) ⟦_⟧ᵀ as Base
open LinR using (gatherAll)
open import AD.Share Raw ops using (share)

module Sm s = Semiring (Rs s)
module O = RealOps ops

open Semiring (Rs s₀) using (Carrier; _*_; 0#)
open import Linear.Sum (Rs s₀) using (∑)

------------------------------------------------------------------------
-- Reference semantics of Signature.Full

⟦_⟧ᴳ : Gens
⟦ inj₁ (inj₁ g) ⟧ᴳ = BodyR.⟦ g ⟧ᴳ
⟦ inj₁ (inj₂ g) ⟧ᴳ = CmpR.⟦ g ⟧ᴳ
⟦ inj₂ (inj₁ g) ⟧ᴳ = LinR.⟦ g ⟧ᴳ
⟦ inj₂ (inj₂ g) ⟧ᴳ = IotaR.⟦ g ⟧ᴳ

------------------------------------------------------------------------
-- Inner products

-- The inner product at s₀ of two tensors of s (zero for other s).
dotTE : ∀ s Z → Dec (s ≡ s₀) → (P Z → Car s) → (P Z → Car s) → Carrier
dotTE s Z (yes refl) a b = ∑ ⌜ Z ⌝ (λ p → a p * b p)
dotTE s Z (no _)     a b = 0#

dotᵗ : ∀ t → ⟦ t ⟧ᵀ → ⟦ t ⟧ᵀ → Carrier
dotᵗ (scalar s)   = BS.dotᵗ (scalar s)
dotᵗ (tensor Z s) = dotTE s Z (s ≟ˢ s₀)

------------------------------------------------------------------------
-- Derivatives and domains

-- A cast between floats casts the tangent; others are constant.
Tcast : Bool → ∀ s t → Car s → Car t
Tcast true  s t v = CmpOps.castᶜ cops s t v
Tcast false s t v = Sm.0# t

-- Between two floats, neither may be s₀ (the inner product lives at s₀).
DefCast : Bool → Scalar → Scalar → Set ℓ₂
DefCast true  s t = Lift ℓ₂ ((¬ s ≡ s₀) ∧ₚ (¬ t ≡ s₀))
DefCast false s t = ⊤

Tᴳ : ∀ {A B} → Σ A B → ⟦ A ⟧ₒ → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
Tᴳ (inj₁ (inj₁ g))                       = BS.Tᴳ g
Tᴳ (inj₁ (inj₂ (lt s)))                  _ _ = Sm.0# i1
Tᴳ (inj₁ (inj₂ (cast s t)))              _ v = Tcast (isFloat s ∧ isFloat t) s t v
Tᴳ (inj₂ (inj₁ (map s fs b)))            xs vs z =
  BS.M.T b (gatherAll fs xs z) (gatherAll fs vs z)
Tᴳ (inj₂ (inj₁ (scatterᵃ s g)))          _ v =
  Linear.Einsum.Base.scatterᶠ (Raw s) ⟦ g ⟧ᵃ v
Tᴳ (inj₂ (inj₁ (reduce s sumᶜ g)))       _ v =
  Linear.Einsum.Base.scatter (Raw s) g v
Tᴳ (inj₂ (inj₁ (reduce s maxᶜ g {v})))   x vt =
  Linear.Einsum.Base.scatter (Raw s) g
    (λ z → Sm._*_ s (share s g x (LinR.⟦ reduce s maxᶜ g {v} ⟧ᴳ x) z) (vt z))
Tᴳ (inj₂ (inj₁ (mapReduce s sumᶜ fs g b))) xs vs =
  Linear.Einsum.Base.scatter (Raw s) g
    (λ z → BS.M.T b (gatherAll fs xs z) (gatherAll fs vs z))
Tᴳ (inj₂ (inj₁ (mapReduce s maxᶜ fs g b {v}))) xs vs =
  Linear.Einsum.Base.scatter (Raw s) g
    (λ z → Sm._*_ s (share s g (λ z → BodyR.⟦ b ⟧ (gatherAll fs xs z))
                             (LinR.⟦ mapReduce s maxᶜ fs g b {v} ⟧ᴳ xs) z)
                    (BS.M.T b (gatherAll fs xs z) (gatherAll fs vs z)))
Tᴳ (inj₂ (inj₂ (iota s n)))              _ _ _ = Sm.0# s
Tᴳ (inj₂ (inj₂ (uitofpᵀ s t Z)))         _ _ _ = Sm.0# t
Tᴳ (inj₂ (inj₂ (scalarᵀ s)))             _ _ _ = Sm.0# s
Tᴳ (inj₂ (inj₂ (gather s t n Y Z)))      (_ , i) (vx , _) (y , z) =
  vx (Signature.Real.BitOps.clampᵇ (RealOps.bits ops) t n (i y) , z)
Tᴳ (inj₂ (inj₂ (scatterAdd s t n Y Z)))  (_ , i) (vv , _) =
  Linear.Einsum.Base.scatterᶠ (Raw s) (λ { (y , z) → Signature.Real.BitOps.clampᵇ (RealOps.bits ops) t n (i y) , z }) vv
Tᴳ (inj₂ (inj₂ (slice s lo m hi Z)))     _       vx       (i , z) = vx (sliceIx lo m hi i , z)
Tᴳ (inj₂ (inj₂ (pad s lo m hi Z)))       _       vx               =
  Linear.Einsum.Base.scatterᶠ (Raw s) (λ { (i , z) → sliceIx lo m hi i , z }) vx
Tᴳ (inj₂ (inj₂ (concat s m n Z)))        _       (vx , vy) (i , z) = concatPick vx vy (splitAt m i) z
Tᴳ (inj₂ (inj₂ (reshape s S T {eq})))    _       vx       t       = vx (reshapeIx S T eq t)

Defᴳ : ∀ {A B} → Σ A B → ⟦ A ⟧ₒ → Set ℓ₂
Defᴳ (inj₁ (inj₁ g))                       = BS.Defᴳ g
Defᴳ (inj₁ (inj₂ (cast s t)))              _ = DefCast (isFloat s ∧ isFloat t) s t
Defᴳ (inj₂ (inj₁ (map s fs b)))            xs = ∀ z → BS.M.Def b (gatherAll fs xs z)
Defᴳ (inj₂ (inj₁ (mapReduce s c fs g b)))  xs = ∀ z → BS.M.Def b (gatherAll fs xs z)
Defᴳ _                                     _ = ⊤

module M = Base.Model ⟦_⟧ᴳ dotᵗ Tᴳ Defᴳ
