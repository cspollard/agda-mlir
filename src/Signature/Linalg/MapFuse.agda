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
--
-- The pass is one rule (mfusionRule) run by the engine of
-- Syntax.Free.Rewrite.
------------------------------------------------------------------------

module Signature.Linalg.MapFuse where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_)

open import Syntax.Ty
open import Data.Maybe.Base using (nothing) renaming (map to mapᴹ)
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
import Syntax.Free.Rewrite
import Syntax.Free Body as B

private
  variable
    X Y W : Obj

------------------------------------------------------------------------
-- The rule: the mfusion axiom, when the consumer's map is a projection

open Syntax.Free.Rewrite Linalg LinalgTh

mfusionRule : Rule
mfusionRule (gen (map s (f ∷ fs) b₂)) ⟨ gen (map _ gs b₁) ∘ h , rest ⟩ =
  mapᴹ (λ p → _ , mfusion f p fs b₂ gs b₁ h rest) (proj? f)
mfusionRule _ _ = nothing

mfuse : X ⇒ Y → X ⇒ Y
mfuse = pass mfusionRule

------------------------------------------------------------------------
-- Correctness: mfuse f is equal to f in the quotient by LinalgTh (the
-- engine's pass-≈), and in the reference semantics the two agree entry
-- by entry.

module Q = Syntax.Free.Quotient Linalg LinalgTh

mfuse-≈ : ∀ (f : X ⇒ Y) → mfuse f Q.≈ f
mfuse-≈ = pass-≈ mfusionRule

module Sound {c ℓ} (Rg : Scalar → RawSemiring c ℓ) (ops : RealOps Rg) where
  open Reference Rg ops
  open import Signature.Linalg.Pointwise Rg ops using (Eq; ≋-refl)
  open import Signature.Linalg.Theory.Sound Rg ops using (resp-≈)

  mfuse-sound : ∀ (f : X ⇒ Y) x → ⟦ mfuse f ⟧ x ≋⟨ Y ⟩ ⟦ f ⟧ x
  mfuse-sound {X = X} f x = resp-≈ (mfuse-≈ f) (≋-refl X x)
