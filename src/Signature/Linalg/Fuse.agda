{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A rewrite pass with a correctness proof: fuse every
-- reduce c g ∘ map fs b  into  mapReduce c fs g b,  whenever the fused
-- generic still meets linalg's side condition.  This removes the
-- intermediate tensor on the iteration shape Z.
--
--   fuse-≈     : fuse f ≈ f   in the quotient by LinalgTh (the pass is an
--                oriented axiom, Signature.Linalg.Theory), hence
--   fuse-sound : ⟦ fuse f ⟧ x ≋ ⟦ f ⟧ x      in every model of the axioms
--                (≋: entry by entry, Signature.Linalg.Pointwise)
--
-- Matching is through a view (View), so that the proof never meets a
-- stuck catch-all clause.
------------------------------------------------------------------------

module Signature.Linalg.Fuse where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.Bool.Properties using () renaming (T? to True?)
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Syntax.Ty
open import Signature.Linalg
open import Signature.Real using (RealOps)
open import Linear.Index using (_⇒ⁱ_)
open import Syntax.Free Linalg
import Syntax.Free.Quotient
open import Signature.Linalg.Theory using (LinalgTh; fusion)

private
  variable
    A B C : Obj

------------------------------------------------------------------------
-- The view of a composite

data View : B ⇒ C → A ⇒ B → Set where
  fusable : ∀ {s c Z Ss T} {fs : Maps Z Ss} {g : Z ⇒ⁱ T} {b} .{v} →
            True (validMapReduce s c fs g) → View (gen (reduce s c g {v})) (gen (map s fs b))
  other   : ∀ {f : B ⇒ C} {g : A ⇒ B} → View f g

private
  decide : ∀ {s c Z Ss T} {fs : Maps Z Ss} {g : Z ⇒ⁱ T} {b} .{v} →
           Dec (True (validMapReduce s c fs g)) → View (gen (reduce s c g {v})) (gen (map s fs b))
  decide (yes p) = fusable p
  decide (no _)  = other

view : (f : B ⇒ C) (g : A ⇒ B) → View f g
view (gen (reduce s c g)) (gen (map _ fs b)) = decide (True? (validMapReduce s c fs g))
view f                  g                  = other

------------------------------------------------------------------------
-- The pass

fuseView : ∀ {f : B ⇒ C} {g : A ⇒ B} → View f g → A ⇒ C
fuseView (fusable {s} {c} {fs = fs} {g} {b} p) = gen (mapReduce s c fs g b {p})
fuseView {f = f} {g = g} other             = f ∘ g

fuse : A ⇒ B → A ⇒ B
fuse id        = id
fuse (f ∘ g)   = fuseView (view (fuse f) (fuse g))
fuse (gen x)   = gen x
fuse !         = !
fuse π₁        = π₁
fuse π₂        = π₂
fuse ⟨ f , g ⟩ = ⟨ fuse f , fuse g ⟩

------------------------------------------------------------------------
-- Soundness: fuse f is equal to f in the quotient by LinalgTh, so the
-- pass is an oriented axiom.  Every model that satisfies the axioms
-- then agrees on f and fuse f.

module Q = Syntax.Free.Quotient Linalg LinalgTh

fuseView-≈ : ∀ {f : B ⇒ C} {g : A ⇒ B} (w : View f g) → fuseView w Q.≈ f ∘ g
fuseView-≈ (fusable {s} {c} {fs = fs} {g} {b} {v} p) = Q.≈-sym (Q.axiom (fusion s c fs g b {v} {p}))
fuseView-≈ other                                     = Q.≈-refl

fuse-≈ : ∀ (f : A ⇒ B) → fuse f Q.≈ f
fuse-≈ id        = Q.≈-refl
fuse-≈ (f ∘ g)   = Q.≈-trans (fuseView-≈ (view (fuse f) (fuse g)))
                             (Q.∘-resp-≈ (fuse-≈ f) (fuse-≈ g))
fuse-≈ (gen _)   = Q.≈-refl
fuse-≈ !         = Q.≈-refl
fuse-≈ π₁        = Q.≈-refl
fuse-≈ π₂        = Q.≈-refl
fuse-≈ ⟨ f , g ⟩ = Q.unique (Q.≈-trans Q.project₁ (Q.≈-sym (fuse-≈ f)))
                            (Q.≈-trans Q.project₂ (Q.≈-sym (fuse-≈ g)))

-- In the reference semantics, over every raw semiring: entry by entry
-- (the axioms of LinalgTh are sound for the pointwise equality, because
-- mfusion is; fusion alone holds on the nose).

module Sound {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R) where
  open Reference R ops
  open import Signature.Linalg.Pointwise R ops using (Eq; ≋-refl)
  open import Signature.Linalg.Theory.Sound R ops using (resp-≈)

  fuse-sound : ∀ (f : A ⇒ B) x → ⟦ fuse f ⟧ x ≋⟨ B ⟩ ⟦ f ⟧ x
  fuse-sound {A = A} f x = resp-≈ (fuse-≈ f) (≋-refl A x)
