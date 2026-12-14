{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The pieces of map-into-map fusion (Signature.Linalg.MapFuse): the
-- index maps and argument shuffles of the fused map.  Separate from
-- the pass so that the theory (Signature.Linalg.Theory) can state the
-- fusion axiom without importing it.
------------------------------------------------------------------------

module Signature.Linalg.MapFuse.Base where

open import Data.List.Base using (List; []; _∷_; _++_)

open import Syntax.Ty
open import Linear.Index using (Prod; _⇒ⁱ_)
open import Linear.Index.Affine using (_⇒ᵃ_; _∘ᵃⁱ_)
open import Signature.Arith using (S)
open import Signature.Real using (Body)
open import Signature.Linalg
open import Syntax.Free Linalg
import Syntax.Free Body as B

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

private
  variable
    X : Obj

-- The two sides: a map whose first input is produced by another map,
-- and the one map over the consumer's iteration space that reads the
-- producer's inputs through the composed index maps.
unfused : ∀ {Z₁ Z₂ Gs Fs} s (f : Z₂ ⇒ᵃ Z₁) (fs : Maps Z₂ Fs) (b₂ : Args (Z₁ ∷ Fs) s B.⇒ S s)
            (gs : Maps Z₁ Gs) (b₁ : Args Gs s B.⇒ S s) (h : X ⇒ Ins Gs s) (rest : X ⇒ Ins Fs s) →
          X ⇒ Tsr Z₂ s
unfused s f fs b₂ gs b₁ h rest = gen (map s (f ∷ fs) b₂) ∘ ⟨ gen (map s gs b₁) ∘ h , rest ⟩

fused : ∀ {Z₁ Z₂ Gs Fs} s (p : Z₂ ⇒ⁱ Z₁) (fs : Maps Z₂ Fs) (b₂ : Args (Z₁ ∷ Fs) s B.⇒ S s)
          (gs : Maps Z₁ Gs) (b₁ : Args Gs s B.⇒ S s) (h : X ⇒ Ins Gs s) (rest : X ⇒ Ins Fs s) →
        X ⇒ Tsr Z₂ s
fused {Gs = Gs} {Fs} s p fs b₂ gs b₁ h rest =
  gen (map s (precomp gs p ++ᵐ fs) (b₂ B.∘ B.⟨ b₁ B.∘ L s Gs Fs , R s Gs Fs ⟩))
  ∘ (append s Gs Fs ∘ ⟨ h , rest ⟩)
