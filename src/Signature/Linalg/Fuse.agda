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
-- The pass is one rule (fusionRule) run by the engine of
-- Syntax.Free.Rewrite.
------------------------------------------------------------------------

module Signature.Linalg.Fuse where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.Bool.Properties using () renaming (T? to True?)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Syntax.Ty
open import Signature.Linalg
open import Signature.Real using (RealOps)
open import Linear.Index using (_⇒ⁱ_)
open import Syntax.Free Linalg
import Syntax.Free.Quotient
import Syntax.Free.Rewrite
open import Signature.Linalg.Theory using (LinalgTh; fusion)

private
  variable
    A B C : Obj

------------------------------------------------------------------------
-- The rule: the fusion axiom, when its side condition holds

open Syntax.Free.Rewrite Linalg LinalgTh

fusionRule : Rule
fusionRule (gen (reduce s c g {v})) (gen (map _ fs b)) = valid (True? (validMapReduce s c fs g))
  where
  valid : Dec (True (validMapReduce s c fs g)) →
          Maybe (∃ (LinalgTh (gen (reduce s c g {v}) ∘ gen (map s fs b))))
  valid (yes p) = just (_ , fusion s c fs g b {v} {p})
  valid (no _)  = nothing
fusionRule _ _ = nothing

fuse : A ⇒ B → A ⇒ B
fuse = pass fusionRule

------------------------------------------------------------------------
-- Soundness: fuse f is equal to f in the quotient by LinalgTh (the
-- engine's pass-≈), so every model that satisfies the axioms agrees on
-- f and fuse f.

module Q = Syntax.Free.Quotient Linalg LinalgTh

fuse-≈ : ∀ (f : A ⇒ B) → fuse f Q.≈ f
fuse-≈ = pass-≈ fusionRule

-- In the reference semantics, over every raw semiring: entry by entry
-- (the axioms of LinalgTh are sound for the pointwise equality, because
-- mfusion is; fusion alone holds on the nose).

module Sound {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R) where
  open Reference R ops
  open import Signature.Linalg.Pointwise R ops using (Eq; ≋-refl)
  open import Signature.Linalg.Theory.Sound R ops using (resp-≈)

  fuse-sound : ∀ (f : A ⇒ B) x → ⟦ fuse f ⟧ x ≋⟨ B ⟩ ⟦ f ⟧ x
  fuse-sound {A = A} f x = resp-≈ (fuse-≈ f) (≋-refl A x)
