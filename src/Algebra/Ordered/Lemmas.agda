{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A few derived laws of ordered Heyting fields (agda-reals'
-- Data.Real.Abstract), not (yet) in agda-reals itself: candidates to
-- upstream.  Everything else (≤ as ¬ (y < x), respect, monotonicity of
-- + in mixed < and ≤, division) comes from agda-reals' bundle.
------------------------------------------------------------------------

open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)

module Algebra.Ordered.Lemmas {c ℓ₁ ℓ₂ ℓ₃} (F : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃) where

open import Algebra.Apartness.Bundles using (HeytingField)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₂)
open import Function.Bundles using (module Equivalence)

open OrderedHeytingField F

open import Algebra.Apartness.Properties.HeytingCommutativeRing
  (HeytingField.heytingCommutativeRing heytingField) public
  using (x#0y#0→xy#0; #-congʳ; #-congˡ)
open import Relation.Binary.Reasoning.Setoid setoid

private
  variable
    a b k x : Carrier

  0+0≈0 : 0# + 0# ≈ 0#
  0+0≈0 = +-identityˡ 0#

-- Positive elements are apart from zero.
pos⇒#0 : 0# < x → x # 0#
pos⇒#0 p = Equivalence.from #⇔<⊎> (inj₂ p)

-- Sums of nonnegatives.
nonneg+pos : 0# ≤ a → 0# < b → 0# < a + b
nonneg+pos ha p = <-respˡ-≈ 0+0≈0 (+-mono-≤-< ha p)

pos+nonneg : 0# < a → 0# ≤ b → 0# < a + b
pos+nonneg p hb = <-respˡ-≈ 0+0≈0 (+-mono-<-≤ p hb)

nonneg+nonneg : 0# ≤ a → 0# ≤ b → 0# ≤ a + b
nonneg+nonneg ha hb = ≤-respˡ-≈ 0+0≈0 (+-mono-≤-≤ ha hb)

-- Cancellation by an element apart from zero.
*-cancelʳ : k # 0# → a * k ≈ b * k → a ≈ b
*-cancelʳ {k} {a} {b} k#0 e = begin
  a                          ≈⟨ *-⁻¹-cancelʳ k#0 a ⟨
  (a * k) * (k ⁻¹[ k#0 ])    ≈⟨ *-congʳ e ⟩
  (b * k) * (k ⁻¹[ k#0 ])    ≈⟨ *-⁻¹-cancelʳ k#0 b ⟩
  b                          ∎
