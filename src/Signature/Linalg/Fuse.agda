{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A rewrite pass with a correctness proof: fuse every
-- reduce c g ∘ map fs b  into  mapReduce c fs g b,  whenever the fused
-- generic still meets linalg's side condition.  This removes the
-- intermediate tensor on the iteration shape Z.
--
--   fuse-sound : ⟦ fuse f ⟧ x ≡ ⟦ f ⟧ x      in every model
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
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)

open import Syntax.Ty
open import Signature.Linalg
open import Signature.Real using (RealOps)
open import Linear.Index using (_⇒ⁱ_)
open import Syntax.Free Linalg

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
-- Soundness, in every raw-semiring model

module Sound {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R) where
  open Reference R ops

  fuseView-sound : ∀ {f : B ⇒ C} {g : A ⇒ B} (w : View f g) x →
                   ⟦ fuseView w ⟧ x ≡ ⟦ f ∘ g ⟧ x
  fuseView-sound (fusable p) x = refl     -- this is Laws.Raw.fusion
  fuseView-sound other       x = refl

  fuse-sound : ∀ (f : A ⇒ B) x → ⟦ fuse f ⟧ x ≡ ⟦ f ⟧ x
  fuse-sound id        x = refl
  fuse-sound (f ∘ g)   x =
    trans (fuseView-sound (view (fuse f) (fuse g)) x)
   (trans (fuse-sound f (⟦ fuse g ⟧ x))
          (cong ⟦ f ⟧ (fuse-sound g x)))
  fuse-sound (gen _)   x = refl
  fuse-sound !         x = refl
  fuse-sound π₁        x = refl
  fuse-sound π₂        x = refl
  fuse-sound ⟨ f , g ⟩ x = cong₂ _,_ (fuse-sound f x) (fuse-sound g x)
