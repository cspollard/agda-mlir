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
open import Syntax.Free Linalg
import Syntax.Free Body as B

private
  variable
    X Y W : Obj

------------------------------------------------------------------------
-- Pieces

-- Read a producer's inputs at the consumer's iteration point.
precomp : ∀ {Z₁ Z₂ Gs} → Maps Z₁ Gs → Z₂ ⇒ⁱ Z₁ → Maps Z₂ Gs
precomp []       f = []
precomp (g ∷ gs) f = (g ∘ᵃⁱ f) ∷ precomp gs f

_++ᵐ_ : ∀ {Z Gs Fs} → Maps Z Gs → Maps Z Fs → Maps Z (Gs ++ Fs)
[]       ++ᵐ fs = fs
(g ∷ gs) ++ᵐ fs = g ∷ (gs ++ᵐ fs)

-- Concatenate input tuples.
append : ∀ s Gs Fs → Ins Gs s × Ins Fs s ⇒ Ins (Gs ++ Fs) s
append s []       Fs = π₂
append s (G ∷ Gs) Fs = ⟨ π₁ ∘ π₁ , append s Gs Fs ∘ ⟨ π₂ ∘ π₁ , π₂ ⟩ ⟩

-- Split region arguments.
L : ∀ s Gs Fs → Args (Gs ++ Fs) s B.⇒ Args Gs s
L s []       Fs = B.!
L s (G ∷ Gs) Fs = B.⟨ B.π₁ , L s Gs Fs B.∘ B.π₂ ⟩

R : ∀ s Gs Fs → Args (Gs ++ Fs) s B.⇒ Args Fs s
R s []       Fs = B.id
R s (G ∷ Gs) Fs = R s Gs Fs B.∘ B.π₂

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
fuseView (fusable {s} {Gs = Gs} {Fs} f (p , _) fs b₂ gs b₁ h rest) =
  gen (map s (precomp gs p ++ᵐ fs) (b₂ B.∘ B.⟨ b₁ B.∘ L s Gs Fs , R s Gs Fs ⟩))
  ∘ (append s Gs Fs ∘ ⟨ h , rest ⟩)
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
-- Correctness

module Sound {c ℓ} (Rg : Scalar → RawSemiring c ℓ) (ops : RealOps Rg) where
  open Reference Rg ops
  open import Signature.Linalg.Pointwise Rg ops

  gather-precomp : ∀ {s Z₁ Z₂ Gs} (gs : Maps Z₁ Gs) (f : Z₂ ⇒ⁱ Z₁) (xs : ⟦ Ins Gs s ⟧ₒ) z →
                   gatherAll (precomp gs f) xs z ≡ gatherAll gs xs (I.⟦ f ⟧ z)
  gather-precomp []       f _        z = refl
  gather-precomp (g ∷ gs) f (x , xs) z = cong₂ _,_ (cong x (⟦⟧-∘ᵃⁱ g f z)) (gather-precomp gs f xs z)

  gather-L : ∀ {s Z Gs Fs} (gs : Maps Z Gs) (fs : Maps Z Fs) (a : ⟦ Ins Gs s ⟧ₒ) (b : ⟦ Ins Fs s ⟧ₒ) z →
             Ar.⟦ L s Gs Fs ⟧ (gatherAll (gs ++ᵐ fs) (⟦ append s Gs Fs ⟧ (a , b)) z) ≡ gatherAll gs a z
  gather-L []       fs _       b z = refl
  gather-L (g ∷ gs) fs (x , a) b z = cong (x (⟦ g ⟧ᵃ z) ,_) (gather-L gs fs a b z)

  gather-R : ∀ {s Z Gs Fs} (gs : Maps Z Gs) (fs : Maps Z Fs) (a : ⟦ Ins Gs s ⟧ₒ) (b : ⟦ Ins Fs s ⟧ₒ) z →
             Ar.⟦ R s Gs Fs ⟧ (gatherAll (gs ++ᵐ fs) (⟦ append s Gs Fs ⟧ (a , b)) z) ≡ gatherAll fs b z
  gather-R []       fs _       b z = refl
  gather-R (g ∷ gs) fs (x , a) b z = gather-R gs fs a b z

  fuseView-sound : ∀ {f : Y ⇒ W} {g : X ⇒ Y} (v : View f g) x → ⟦ fuseView v ⟧ x ≋⟨ W ⟩ ⟦ f ∘ g ⟧ x
  fuseView-sound (fusable f (p , e) fs b₂ gs b₁ h rest) x = λ z →
    cong Ar.⟦ b₂ ⟧ (cong₂ _,_
      (cong Ar.⟦ b₁ ⟧ (trans (gather-L (precomp gs p) fs (⟦ h ⟧ x) (⟦ rest ⟧ x) z)
                      (trans (gather-precomp gs p (⟦ h ⟧ x) z)
                             (cong (gatherAll gs (⟦ h ⟧ x)) (e z)))))
      (gather-R (precomp gs p) fs (⟦ h ⟧ x) (⟦ rest ⟧ x) z))
  fuseView-sound {W = W} (other {f = f} {g = g}) x = ≋-refl W (⟦ f ∘ g ⟧ x)

  mfuse-sound : ∀ (f : X ⇒ Y) x → ⟦ mfuse f ⟧ x ≋⟨ Y ⟩ ⟦ f ⟧ x
  mfuse-sound {Y = Y} id        x = ≋-refl Y x
  mfuse-sound {Y = Y} (f ∘ g)   x =
    ≋-trans Y (fuseView-sound (view (mfuse f) (mfuse g)) x)
   (≋-trans Y (⟦⟧-resp (mfuse f) (mfuse-sound g x))
              (mfuse-sound f (⟦ g ⟧ x)))
  mfuse-sound {Y = Y} (gen g)   x = ≋-refl Y (⟦ gen g ⟧ x)
  mfuse-sound {Y = Y} !         x = ≋-refl Y _
  mfuse-sound {Y = Y} π₁        x = ≋-refl Y _
  mfuse-sound {Y = Y} π₂        x = ≋-refl Y _
  mfuse-sound ⟨ f , g ⟩         x = mfuse-sound f x , mfuse-sound g x
