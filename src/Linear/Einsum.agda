{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Einsum as a span.
--
-- A binary contraction is given by index maps out of an iteration
-- shape Z:   S₁ ←f₁− Z −f₂→ S₂   and   Z −g→ T,  and computes
--
--     g_! (f₁* x · f₂* y)
--
-- i.e. gather both inputs along Z, multiply pointwise, and sum over
-- the fibres of g.  This is exactly a linalg.generic with indexing
-- maps (f₁, f₂, g); the axes of Z that g drops are reductions.
--
-- Theorem (matmul): with Z = T ⊗ U ⊗ S and the evident legs, the
-- contraction of N : R^(T⊗U) and M : R^(U⊗S) is the composite N ∘ M
-- in Lin.  Only a semiring is needed.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)

module Linear.Einsum {c ℓ} (R : Semiring c ℓ) where

open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import Linear.Shape as Sh using (Pos)
open import Linear.Sum R
open import Linear.Lin R
open import Linear.Index
open import Linear.Einsum.Base (Semiring.rawSemiring R) public

open Semiring R hiding (zero; _≈_)
  renaming (refl to reflᴿ; sym to symᴿ; trans to transᴿ)
open Semiring R using () renaming (_≈_ to _≈ᴿ_)
open import Relation.Binary.Reasoning.Setoid setoid

private
  variable
    S S₁ S₂ T U Z : Prod

------------------------------------------------------------------------
-- Matrix multiplication

-- Legs of the span  T⊗U ← T⊗U⊗S → U⊗S,  and the output map to T⊗S.
module MatMul (T U S : Prod) where

  Zm : Prod
  Zm = T ⊗ U ⊗ S

  legN : Zm ⇒ⁱ (T ⊗ U)
  legN = π₁ⁱ , π₁ⁱ ∘ⁱ π₂ⁱ

  legM : Zm ⇒ⁱ (U ⊗ S)
  legM = π₂ⁱ

  out : Zm ⇒ⁱ (T ⊗ S)
  out = π₁ⁱ , π₂ⁱ ∘ⁱ π₂ⁱ

  -- Matrices as vectors on (codomain ⊗ domain).
  vec : Mat ⌜ S₁ ⌝ ⌜ S₂ ⌝ → Vec (S₂ ⊗ S₁)
  vec M (t , s) = M t s

  matmul : Vec (T ⊗ U) → Vec (U ⊗ S) → Vec (T ⊗ S)
  matmul = contract legN legM out

  -- What the legs compute.
  out-⟦⟧ : ∀ t u s → ⟦ out ⟧ (t , u , s) ≡ (t , s)
  out-⟦⟧ t u s =
    ≡.cong₂ _,_ (⟦⟧-π₁ {T} {U ⊗ S} t (u , s))
                (≡.trans (⟦⟧-∘ π₂ⁱ π₂ⁱ (t , u , s))
                 (≡.trans (≡.cong ⟦ π₂ⁱ {U} {S} ⟧ (⟦⟧-π₂ {T} {U ⊗ S} t (u , s)))
                          (⟦⟧-π₂ {U} {S} u s)))

  legN-⟦⟧ : ∀ t u s → ⟦ legN ⟧ (t , u , s) ≡ (t , u)
  legN-⟦⟧ t u s =
    ≡.cong₂ _,_ (⟦⟧-π₁ {T} {U ⊗ S} t (u , s))
                (≡.trans (⟦⟧-∘ π₁ⁱ π₂ⁱ (t , u , s))
                 (≡.trans (≡.cong ⟦ π₁ⁱ {U} {S} ⟧ (⟦⟧-π₂ {T} {U ⊗ S} t (u , s)))
                          (⟦⟧-π₁ {U} {S} u s)))

  legM-⟦⟧ : ∀ t u s → ⟦ legM ⟧ (t , u , s) ≡ (u , s)
  legM-⟦⟧ t u s = ⟦⟧-π₂ {T} {U ⊗ S} t (u , s)

  matmul-∘ : ∀ (N : Mat ⌜ U ⌝ ⌜ T ⌝) (M : Mat ⌜ S ⌝ ⌜ U ⌝) t s →
             matmul (vec N) (vec M) (t , s) ≈ᴿ (N ∘M M) t s
  matmul-∘ N M t s = begin
    ∑ ⌜ T ⌝ (λ t′ → ∑ ⌜ U ⌝ (λ u → ∑ ⌜ S ⌝ (λ s′ →
      δ ⌜ T ⊗ S ⌝ (t , s) (⟦ out ⟧ (t′ , u , s′)) *
      (vec N (⟦ legN ⟧ (t′ , u , s′)) * vec M (⟦ legM ⟧ (t′ , u , s′))))))
      ≈⟨ ∑-cong ⌜ T ⌝ (λ t′ → ∑-cong ⌜ U ⌝ (λ u → ∑-cong ⌜ S ⌝ (λ s′ →
           *-cong (reflexive (≡.cong (δ ⌜ T ⊗ S ⌝ (t , s)) (out-⟦⟧ t′ u s′)))
                  (*-cong (reflexive (≡.cong (vec N) (legN-⟦⟧ t′ u s′)))
                          (reflexive (≡.cong (vec M) (legM-⟦⟧ t′ u s′))))))) ⟩
    ∑ ⌜ T ⌝ (λ t′ → ∑ ⌜ U ⌝ (λ u → ∑ ⌜ S ⌝ (λ s′ →
      (δ ⌜ T ⌝ t t′ * δ ⌜ S ⌝ s s′) * (N t′ u * M u s′))))
      ≈⟨ ∑-cong ⌜ T ⌝ (λ t′ → ∑-cong ⌜ U ⌝ (λ u → ∑-cong ⌜ S ⌝ (λ s′ → *-assoc _ _ _))) ⟩
    ∑ ⌜ T ⌝ (λ t′ → ∑ ⌜ U ⌝ (λ u → ∑ ⌜ S ⌝ (λ s′ →
      δ ⌜ T ⌝ t t′ * (δ ⌜ S ⌝ s s′ * (N t′ u * M u s′)))))
      ≈⟨ ∑-cong ⌜ T ⌝ (λ t′ → transᴿ
           (∑-cong ⌜ U ⌝ (λ u → symᴿ (∑-*ˡ ⌜ S ⌝ _ _)))
           (symᴿ (∑-*ˡ ⌜ U ⌝ _ _))) ⟩
    ∑ ⌜ T ⌝ (λ t′ → δ ⌜ T ⌝ t t′ *
      ∑ ⌜ U ⌝ (λ u → ∑ ⌜ S ⌝ (λ s′ → δ ⌜ S ⌝ s s′ * (N t′ u * M u s′))))
      ≈⟨ ∑-δˡ ⌜ T ⌝ t _ ⟩
    ∑ ⌜ U ⌝ (λ u → ∑ ⌜ S ⌝ (λ s′ → δ ⌜ S ⌝ s s′ * (N t u * M u s′)))
      ≈⟨ ∑-cong ⌜ U ⌝ (λ u → ∑-δˡ ⌜ S ⌝ s (λ s′ → N t u * M u s′)) ⟩
    ∑ ⌜ U ⌝ (λ u → N t u * M u s)  ∎

------------------------------------------------------------------------
-- Summing over the fibres of a projection: with Z = T ⊗ U and the
-- output map π₁ⁱ, the sum over the fibre of t is the sum over U.
-- (Named-axis einsums have this form: Linear.Einsum.Spec.)

scatter-π₁ : ∀ T U (v : Vec (T ⊗ U)) (t : P T) → scatter (π₁ⁱ {T} {U}) v t ≈ᴿ ∑ ⌜ U ⌝ (λ u → v (t , u))
scatter-π₁ T U v t = begin
  ∑ ⌜ T ⌝ (λ t′ → ∑ ⌜ U ⌝ (λ u → δ ⌜ T ⌝ t (⟦ π₁ⁱ {T} {U} ⟧ (t′ , u)) * v (t′ , u)))
    ≈⟨ ∑-cong ⌜ T ⌝ (λ t′ → ∑-cong ⌜ U ⌝ (λ u →
         reflexive (≡.cong (λ q → δ ⌜ T ⌝ t q * v (t′ , u)) (⟦⟧-π₁ {T} {U} t′ u)))) ⟩
  ∑ ⌜ T ⌝ (λ t′ → ∑ ⌜ U ⌝ (λ u → δ ⌜ T ⌝ t t′ * v (t′ , u)))
    ≈⟨ ∑-cong ⌜ T ⌝ (λ t′ → symᴿ (∑-*ˡ ⌜ U ⌝ _ _)) ⟩
  ∑ ⌜ T ⌝ (λ t′ → δ ⌜ T ⌝ t t′ * ∑ ⌜ U ⌝ (λ u → v (t′ , u)))
    ≈⟨ ∑-δˡ ⌜ T ⌝ t _ ⟩
  ∑ ⌜ U ⌝ (λ u → v (t , u))  ∎
