{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Einsum along a span: the definitions, over raw semiring operations.
-- See Linear.Einsum for the explanation and the laws.
------------------------------------------------------------------------

open import Algebra.Bundles.Raw using (RawSemiring)

module Linear.Einsum.Base {c ℓ} (R : RawSemiring c ℓ) where

open import Linear.Shape as Sh using (Pos)
open import Linear.Sum.Base R
open import Linear.Index

open RawSemiring R

private
  variable
    S S₁ S₂ T Z : Prod

Vec : Prod → Set c
Vec S = P S → Carrier

-- Gather along f (this is apply (⟦ f ⟧ *) up to ∑-δˡ; see Reindex).
gather : Z ⇒ⁱ S → Vec S → Vec Z
gather f x z = x (⟦ f ⟧ z)

-- Sum over the fibres of any function φ : P Z → P T (an index map, or
-- an affine map with windows: Linear.Index.Affine).
scatterᶠ : (P Z → P T) → Vec Z → Vec T
scatterᶠ {Z} {T} φ v t = ∑ ⌜ Z ⌝ (λ z → δ ⌜ T ⌝ t (φ z) * v z)

-- Sum over the fibres of g (this is apply (⟦ g ⟧ !)).
scatter : Z ⇒ⁱ T → Vec Z → Vec T
scatter {Z} {T} g = scatterᶠ ⟦ g ⟧

contract : (f₁ : Z ⇒ⁱ S₁) (f₂ : Z ⇒ⁱ S₂) (g : Z ⇒ⁱ T) → Vec S₁ → Vec S₂ → Vec T
contract f₁ f₂ g x y = scatter g (λ z → gather f₁ x z * gather f₂ y z)

