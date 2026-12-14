{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Map-into-map fusion, with a correctness proof.
--
-- A map whose first input is produced by another map,
--
--   map (f ∷ fs) b₂ ∘ ⟨ map gs b₁ ∘ h , rest ⟩,
--
-- becomes one map over the consumer's iteration space that reads the
-- producer's inputs through the composed index maps gs ∘ᵃⁱ f:
--
--   map ((gs ∘ᵃⁱ f) ++ fs) (b₂ ∘ ⟨ b₁ ∘ L , R ⟩) ∘ append ∘ ⟨ h , rest ⟩
--
-- The producer's maps may be affine (windows); f must be a projection
-- (decided by proj?), since windows of windows are not affine maps.
--
-- (L, R split the region's arguments; append concatenates the input
-- tuples).  The intermediate tensor disappears; its entries are
-- recomputed at each use, which is the trade-off of fusion.
--
--   mfuse-sound : ⟦ mfuse f ⟧ x ≋ ⟦ f ⟧ x      in every model,
--
-- pointwise (Signature.Linalg.Pointwise), since composing index maps
-- agrees with composing their meanings only entry by entry.  One
-- level per position: a fused map is not fused again with the
-- producers of its new inputs in the same pass.
------------------------------------------------------------------------

module Signature.Linalg.MapFuse where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)

open import Syntax.Ty
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Linear.Index using (Prod; _⇒ⁱ_)
open import Linear.Index.Affine using (_⇒ᵃ_; _∘ᵃⁱ_; ⟦⟧-∘ᵃⁱ; Proj; proj?; ⟦_⟧ᵃ)
import Linear.Index as I
open import Signature.Arith using (S)
open import Signature.Real using (Body; RealOps)
open import Signature.Linalg
open import Signature.Linalg.MapFuse.Base
open import Signature.Linalg.Theory using (LinalgTh; mfusion)
open import Syntax.Free Linalg
import Syntax.Free.Quotient
import Syntax.Free Body as B

private
  variable
    X Y W : Obj

------------------------------------------------------------------------
-- The view, and the rewrite

data View : Y ⇒ W → X ⇒ Y → Set where
  fusable : ∀ {s Z₁ Z₂ X Gs Fs} (f : Z₂ ⇒ᵃ Z₁) (p : Proj f) (fs : Maps Z₂ Fs) (b₂ : Args (Z₁ ∷ Fs) s B.⇒ S s)
            (gs : Maps Z₁ Gs) (b₁ : Args Gs s B.⇒ S s) (h : X ⇒ Ins Gs s) (rest : X ⇒ Ins Fs s) →
            View (gen (map s (f ∷ fs) b₂)) ⟨ gen (map s gs b₁) ∘ h , rest ⟩
  other   : ∀ {f : Y ⇒ W} {g : X ⇒ Y} → View f g

view : (f : Y ⇒ W) (g : X ⇒ Y) → View f g
view (gen (map s (f ∷ fs) b₂)) ⟨ gen (map _ gs b₁) ∘ h , rest ⟩ = byProj (proj? f)
  where
  byProj : Maybe (Proj f) → View _ _
  byProj (just p) = fusable f p fs b₂ gs b₁ h rest
  byProj nothing  = other
view _ _ = other

fuseView : ∀ {f : Y ⇒ W} {g : X ⇒ Y} → View f g → X ⇒ W
fuseView (fusable {s} f (p , _) fs b₂ gs b₁ h rest) = fused s p fs b₂ gs b₁ h rest
fuseView (other {f = f} {g = g}) = f ∘ g

mfuse : X ⇒ Y → X ⇒ Y
mfuse id        = id
mfuse (f ∘ g)   = fuseView (view (mfuse f) (mfuse g))
mfuse (gen g)   = gen g
mfuse !         = !
mfuse π₁        = π₁
mfuse π₂        = π₂
mfuse ⟨ f , g ⟩ = ⟨ mfuse f , mfuse g ⟩

------------------------------------------------------------------------
-- Correctness: mfuse f is equal to f in the quotient by LinalgTh, so the
-- pass is an oriented axiom (mfusion), and in the reference semantics
-- the two agree entry by entry.

module Q = Syntax.Free.Quotient Linalg LinalgTh

fuseView-≈ : ∀ {f : Y ⇒ W} {g : X ⇒ Y} (v : View f g) → fuseView v Q.≈ f ∘ g
fuseView-≈ (fusable f pr fs b₂ gs b₁ h rest) = Q.≈-sym (Q.axiom (mfusion f pr fs b₂ gs b₁ h rest))
fuseView-≈ other                             = Q.≈-refl

mfuse-≈ : ∀ (f : X ⇒ Y) → mfuse f Q.≈ f
mfuse-≈ id        = Q.≈-refl
mfuse-≈ (f ∘ g)   = Q.≈-trans (fuseView-≈ (view (mfuse f) (mfuse g)))
                              (Q.∘-resp-≈ (mfuse-≈ f) (mfuse-≈ g))
mfuse-≈ (gen _)   = Q.≈-refl
mfuse-≈ !         = Q.≈-refl
mfuse-≈ π₁        = Q.≈-refl
mfuse-≈ π₂        = Q.≈-refl
mfuse-≈ ⟨ f , g ⟩ = Q.unique (Q.≈-trans Q.project₁ (Q.≈-sym (mfuse-≈ f)))
                             (Q.≈-trans Q.project₂ (Q.≈-sym (mfuse-≈ g)))

module Sound {c ℓ} (Rg : Scalar → RawSemiring c ℓ) (ops : RealOps Rg) where
  open Reference Rg ops
  open import Signature.Linalg.Pointwise Rg ops using (Eq; ≋-refl)
  open import Signature.Linalg.Theory.Sound Rg ops using (resp-≈)

  mfuse-sound : ∀ (f : X ⇒ Y) x → ⟦ mfuse f ⟧ x ≋⟨ Y ⟩ ⟦ f ⟧ x
  mfuse-sound {X = X} f x = resp-≈ (mfuse-≈ f) (≋-refl X x)
