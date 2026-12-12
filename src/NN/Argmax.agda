{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Row-wise argmax, as a morphism of 𝓕 (Linalg ⊕ Iota), floats only:
--
--   argmax z i = m − max_k ( [z(i,k) ≥ mx(i)] · (m − k) ),
--   mx i       = max_k z(i,k)
--
-- The indicator is 1 exactly at the maxima, so the max picks the
-- smallest maximising k (ties go to the first, as NumPy's argmax).  The
-- result is the index as a value of s (exact in f32 up to 2^24).
--
-- k comes from iota (Signature.Iota): without it every tensor built
-- from constants is constant, and no index could be read off.
------------------------------------------------------------------------

module NN.Argmax where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)

open import Syntax.Ty
open import Syntax.Sig using (Sig; _⊕_)
open import Linear.Index using (ι; _⊗_; π₁ⁱ; π₂ⁱ)
open import Linear.Index.Affine using (idᵃ; fromⁱ)
open import Signature.Arith using (S; isFloat; mul; const)
open import Signature.Real using (Body)
import Signature.Real as Re
open import Signature.Linalg using (Linalg; Tsr; map; reduce; maxᶜ; both; []; _∷_)
open import Signature.Iota using (Iota; iota)
import Syntax.Free Body as B

LI : Sig
LI = Linalg ⊕ Iota

import Syntax.Free LI as F
open F using (_⇒_)

module _ (s : Scalar) .(fl : True (isFloat s)) where

  private
    lit : ∀ {A} → ℕ → A B.⇒ S s
    lit n = B.gen (inj₁ (const s n)) B.∘ B.!

    sub : ∀ {A} → A B.⇒ S s → A B.⇒ S s → A B.⇒ S s
    sub f g = B.gen (inj₂ (Re.sub s {fl})) B.∘ B.⟨ f , g ⟩

    L : ∀ {A B} → Linalg A B → A ⇒ B
    L g = F.gen (inj₁ g)

  argmax : ∀ b m → Tsr (ι b ⊗ ι m) s ⇒ Tsr (ι b) s
  argmax b m = L (map s (idᵃ _ ∷ []) (sub (lit m) B.π₁)) F.∘ F.⟨ best , F.! ⟩
    where
      rowMax : ∀ {A} → A ⇒ Tsr (ι b ⊗ ι m) s → A ⇒ Tsr (ι b) s
      rowMax t = L (reduce s maxᶜ π₁ⁱ {both fl tt}) F.∘ t

      -- (z, mx, k) ↦ [z ≥ mx] · (m − k)
      score : S s × (S s × (S s × 𝟙)) B.⇒ S s
      score = B.gen (inj₁ (mul s))
              B.∘ B.⟨ B.gen (inj₂ (Re.ge s {fl})) B.∘ B.⟨ B.π₁ , B.π₁ B.∘ B.π₂ ⟩
                    , sub (lit m) (B.π₁ B.∘ B.π₂ B.∘ B.π₂) ⟩

      scores : Tsr (ι b ⊗ ι m) s ⇒ Tsr (ι b ⊗ ι m) s
      scores = L (map s (idᵃ _ ∷ fromⁱ π₁ⁱ ∷ fromⁱ π₂ⁱ ∷ []) score)
               F.∘ F.⟨ F.id , F.⟨ rowMax F.id , F.⟨ F.gen (inj₂ (iota s m)) F.∘ F.! , F.! ⟩ ⟩ ⟩

      best : Tsr (ι b ⊗ ι m) s ⇒ Tsr (ι b) s
      best = rowMax scores
