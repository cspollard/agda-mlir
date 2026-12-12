{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Derived laws of ordered Heyting fields.
--
-- LOCAL STAND-IN (see Algebra.Ordered.Field): to be replaced by the
-- corresponding agda-reals properties module.
--
-- x ≤ y is ¬ (y < x).  Everything here is constructive: positivity of
-- sums goes through cotransitivity, inverses through the apartness.
------------------------------------------------------------------------

open import Algebra.Ordered.Field using (OrderedHeytingField)

module Algebra.Ordered.Field.Properties {c ℓ₁ ℓ₂} (F : OrderedHeytingField c ℓ₁ ℓ₂) where

open import Algebra.Apartness.Bundles using (HeytingCommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Function.Base using (id)
open import Relation.Binary.Core using (Rel)
open import Relation.Nullary.Negation using (¬_)

open OrderedHeytingField F

private
  HCR : HeytingCommutativeRing c ℓ₁ ℓ₂
  HCR = record { isHeytingCommutativeRing = isHeytingCommutativeRing }

open import Algebra.Apartness.Properties.HeytingCommutativeRing HCR public
  using (x-0≈x; x#0y#0→xy#0; #-congʳ; #-congˡ)
open import Relation.Binary.Reasoning.Setoid setoid

private
  variable
    a b k x y z : Carrier

------------------------------------------------------------------------
-- The strict order and ≤

<-irrefl : ¬ (x < x)
<-irrefl p = <-asym p p

<-respʳ-≈ : y ≈ z → x < y → x < z
<-respʳ-≈ = proj₁ <-resp-≈

<-respˡ-≈ : x ≈ z → x < y → z < y
<-respˡ-≈ = proj₂ <-resp-≈

infix 4 _≤_
_≤_ : Rel Carrier ℓ₂
x ≤ y = ¬ (y < x)

<⇒≤ : x < y → x ≤ y
<⇒≤ p q = <-asym p q

≤-refl : x ≤ x
≤-refl = <-irrefl

≤-respʳ-≈ : y ≈ z → x ≤ y → x ≤ z
≤-respʳ-≈ e h q = h (<-respˡ-≈ (sym e) q)

≤-respˡ-≈ : x ≈ z → x ≤ y → z ≤ y
≤-respˡ-≈ e h q = h (<-respʳ-≈ (sym e) q)

-- Positive elements are apart from zero.
pos⇒#0 : 0# < x → x # 0#
pos⇒#0 p = #-sym (<⇒# p)

------------------------------------------------------------------------
-- Sums of nonnegatives

private
  a<a+b : 0# < b → a < a + b
  a<a+b {b} {a} p = <-respʳ-≈ (+-comm b a) (<-respˡ-≈ (+-identityˡ a) (+-monoʳ-< a p))

  a+b-a≈b : ∀ a b → a + b + - a ≈ b
  a+b-a≈b a b = begin
    a + b + - a     ≈⟨ +-congʳ (+-comm a b) ⟩
    b + a + - a     ≈⟨ +-assoc b a (- a) ⟩
    b + (a + - a)   ≈⟨ +-congˡ (-‿inverseʳ a) ⟩
    b + 0#          ≈⟨ +-identityʳ b ⟩
    b               ∎

nonneg+pos : 0# ≤ a → 0# < b → 0# < a + b
nonneg+pos ha p = [ (λ q → ⊥-elim (ha q)) , id ]′ (<-cotrans (a<a+b p) 0#)

pos+nonneg : 0# < a → 0# ≤ b → 0# < a + b
pos+nonneg {a} {b} p hb = <-respʳ-≈ (+-comm b a) (nonneg+pos hb p)

nonneg+nonneg : 0# ≤ a → 0# ≤ b → 0# ≤ a + b
nonneg+nonneg {a} {b} ha hb q = [ left , ha ]′ (<-cotrans q a)
  where
  left : a + b < a → _
  left r = hb (<-respˡ-≈ (a+b-a≈b a b) (<-respʳ-≈ (-‿inverseʳ a) (+-monoʳ-< (- a) r)))

------------------------------------------------------------------------
-- Cancellation by an element apart from zero

*-cancelʳ : k # 0# → a * k ≈ b * k → a ≈ b
*-cancelʳ {k} {a} {b} k#0 e = go (#⇒invertible k#0)
  where
  go : _ → a ≈ b
  go (k⁻¹ , _ , r) = begin
    a                ≈⟨ *-identityʳ a ⟨
    a * 1#           ≈⟨ *-congˡ kk ⟨
    a * (k * k⁻¹)    ≈⟨ *-assoc a k k⁻¹ ⟨
    a * k * k⁻¹      ≈⟨ *-congʳ e ⟩
    b * k * k⁻¹      ≈⟨ *-assoc b k k⁻¹ ⟩
    b * (k * k⁻¹)    ≈⟨ *-congˡ kk ⟩
    b * 1#           ≈⟨ *-identityʳ b ⟩
    b                ∎
    where
    kk : k * k⁻¹ ≈ 1#
    kk = trans (*-congʳ (sym (x-0≈x k))) r
