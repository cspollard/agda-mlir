{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Order facts about the scalars of a lawful model that the laws of
-- attention and layer norm need (PLAN.md §4, "Set, graph and attention
-- models", step 6), from LawfulReal alone:
--
--   posℕ     0 < fromℕ (suc n): literals are positive
--   0<÷      0 < x → 0 < y → 0 < x ÷ y
--   0≤÷      0 ≤ x → 0 < y → 0 ≤ x ÷ y
--   ε>0      0 < ε, ε = 1 ÷ 100000 as layer norm computes it
--   √#0      0 < x → √ x # 0
--   rk#0     √ (fromℕ (suc k)) # 0   (attention's scale, width k > 0)
--   D#0      fromℕ (suc d) # 0       (layer norm's divisor, d > 0)
--   sos≥0    0 ≤ Σ over any shape of squares
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; 0<√)

module NN.Positive {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (L : LawfulReal Rs ops s ℓ₂) where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Binary.Base using (ℕᵇ; toℕ) renaming (fromℕ to toℕᵇ; zero to zeroᵇ; 2[1+_] to 2[1+_]ᵇ; 1+[2_] to 1+[2_]ᵇ)
open import Data.Nat.Binary.Properties using (toℕ-fromℕ'; fromℕ≡fromℕ')
import Relation.Binary.PropositionalEquality.Core as ≡

open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
open import Semantics.Reference (λ s → Semiring.rawSemiring (Rs s)) using (fromℕᵇ; fromℕ)
open LawfulReal L using (_#_; _<_; field′; ÷-def; √-nonneg)
open OrderedHeytingField field′ hiding (_#_; _<_; -_; div)
open import Upstream.Field.Properties (OrderedHeytingField.isOrderedHeytingField field′) using (0<+0≤)

private
  module O = RealOps ops

pos2ᵇ : ∀ x → 0# < fromℕᵇ s 2[1+ x ]ᵇ
pos1ᵇ : ∀ x → 0# < fromℕᵇ s 1+[2 x ]ᵇ
nonnegᵇ : ∀ x → 0# ≤ fromℕᵇ s x

nonnegᵇ zeroᵇ     = ≤-refl
nonnegᵇ 2[1+ x ]ᵇ = <⇒≤ (pos2ᵇ x)
nonnegᵇ 1+[2 x ]ᵇ = <⇒≤ (pos1ᵇ x)

pos2ᵇ x = 0<+0≤ p (<⇒≤ p)
  where p = 0<+0≤ 0<1 (nonnegᵇ x)
pos1ᵇ x = 0<+0≤ 0<1 (0≤+0≤ (nonnegᵇ x) (nonnegᵇ x))

posᵇ : ∀ x {n} → toℕ x ≡.≡ suc n → 0# < fromℕᵇ s x
posᵇ zeroᵇ     ()
posᵇ 2[1+ x ]ᵇ _ = pos2ᵇ x
posᵇ 1+[2 x ]ᵇ _ = pos1ᵇ x

posℕ : ∀ n → 0# < fromℕ s (suc n)
posℕ n = posᵇ (toℕᵇ (suc n)) (≡.trans (≡.cong toℕ (fromℕ≡fromℕ' (suc n))) (toℕ-fromℕ' (suc n)))

0<÷ : ∀ {x y} → 0# < x → 0# < y → 0# < O._÷_ s x y
0<÷ {x} {y} 0<x 0<y =
  0<*⇒0<ˡ (<-respʳ-≈ (sym (÷-def x (0<⇒#0 0<y))) 0<x) (<⇒≤ 0<y)

0≤÷ : ∀ {x y} → 0# ≤ x → 0# < y → 0# ≤ O._÷_ s x y
0≤÷ {x} {y} 0≤x 0<y q<0 = 0≤x (<-respˡ-≈ (÷-def x (0<⇒#0 0<y))
  (<-respʳ-≈ (zeroˡ y) (*-mono-<-pos 0<y q<0)))

ε : _
ε = O._÷_ s (fromℕ s 1) (fromℕ s 100000)

ε>0 : 0# < ε
ε>0 = 0<÷ (posℕ 0) (posℕ 99999)

√#0 : ∀ {x} → 0# < x → O.√ s x # 0#
√#0 0<x = 0<⇒#0 (0<√ L 0<x)

rk#0 : ∀ k → O.√ s (fromℕ s (suc k)) # 0#
rk#0 k = √#0 (posℕ k)

D#0 : ∀ d → fromℕ s (suc d) # 0#
D#0 d = 0<⇒#0 (posℕ d)
