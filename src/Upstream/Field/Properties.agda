{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Field.Properties
-- (UPSTREAM.md): derived laws of ordered Heyting fields that agda-reals
-- lacks.  Same parameter as the target module.
--
--   0<+0≤      0 < x → 0 ≤ y → 0 < x + y   (agda-reals has 0<+0<, 0≤+0<, 0≤+0≤)
--   *-cancelʳ  cancellation by an element apart from zero
--   ≤⇒-≤0      x ≤ y → x − y ≤ 0           (the dual of ≤⇒0≤-)
--   x[1-x]≤1   0 ≤ x ≤ 1 → x·(1 − x) ≤ 1
--   0<+⇒0<⊎0<  0 < x + y → 0 < x ∨ 0 < y   (cotransitivity)
--   0<*0<      0 < x → 0 < y → 0 < x · y
--   ⁻¹-anti-≤  0 < x → x ≤ y → y⁻¹ ≤ x⁻¹
--   x≤x+y      0 ≤ y → x ≤ x + y
--   x-y≤x      0 ≤ y → x − y ≤ x
--   x-y≤x-z+c  z ≤ y + c → x − y ≤ (x − z) + c
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

module Upstream.Field.Properties
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)

open IsOrderedHeytingField F
private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR
open import Data.Real.Abstract.Field.Properties F
  using (x-y+y≈x; +-reflects-≤; *-⁻¹-cancelʳ; ⁻¹-inverse; ⁻¹-inverseˡ; 0<⇒0<⁻¹; 0<⇒#0; _⁻¹[_]; +-mono-<-≤; +-mono-≤; +-mono-≤ˡ; *-mono-≤-nonneg; +-reflects-<; *-mono-<-pos)

0<+0≤ : ∀ {x y} → 0# < x → 0# ≤ y → 0# < (x + y)
0<+0≤ p q = <-respˡ-≈ (+-identityˡ 0#) (+-mono-<-≤ p q)

*-cancelʳ : ∀ {k x y} → k # 0# → (x * k) ≈ (y * k) → x ≈ y
*-cancelʳ {k} {x} {y} k#0 e =
  trans (sym (*-⁻¹-cancelʳ k#0 x)) (trans (*-congʳ e) (*-⁻¹-cancelʳ k#0 y))

≤⇒-≤0 : ∀ {x y} → x ≤ y → (x - y) ≤ 0#
≤⇒-≤0 {x} {y} x≤y = ≤-respʳ-≈ (-‿inverseʳ y) (+-mono-≤ (- y) x≤y)

x[1-x]≤1 : ∀ {x} → 0# ≤ x → x ≤ 1# → (x * (1# - x)) ≤ 1#
x[1-x]≤1 {x} 0≤x x≤1 =
  ≤-trans (*-mono-≤-nonneg 0≤1-x x≤1)
  (≤-respˡ-≈ (sym (*-identityˡ (1# - x)))
    (≤-respʳ-≈ (+-identityʳ 1#) (+-mono-≤ˡ 1# (≤-respˡ-≈ (+-identityˡ (- x)) (≤⇒-≤0 0≤x)))))
  where
  0≤1-x : 0# ≤ (1# - x)
  0≤1-x = ≤-respˡ-≈ (-‿inverseʳ x) (+-mono-≤ (- x) x≤1)

0<+⇒0<⊎0< : ∀ {x y} → 0# < (x + y) → (0# < x) ⊎ (0# < y)
0<+⇒0<⊎0< {x} {y} p = [ inj₁ , (λ x<x+y → inj₂ (+-reflects-< x (<-respˡ-≈ (sym (+-identityˡ x)) (<-respʳ-≈ (+-comm x y) x<x+y)))) ]′ (cotrans p x)

0<*0< : ∀ {x y} → 0# < x → 0# < y → 0# < (x * y)
0<*0< {x} {y} 0<x 0<y = <-respˡ-≈ (zeroˡ y) (*-mono-<-pos 0<y 0<x)

-- the inverse is antitone on the positives
⁻¹-anti-≤ : ∀ {x y} (p : x # 0#) (q : y # 0#) → 0# < x → x ≤ y → (y ⁻¹[ q ]) ≤ (x ⁻¹[ p ])
⁻¹-anti-≤ {x} {y} p q 0<x x≤y =
  ≤-trans (≤-respˡ-≈ (sym iy≈) (*-mono-≤-nonneg (<⇒≤ (0<⇒0<⁻¹ 0<x p)) bx≤1))
          (≤-respʳ-≈ (*-identityˡ ix) ≤-refl)
  where
  ix iy : A
  ix = x ⁻¹[ p ]
  iy = y ⁻¹[ q ]

  0<y : 0# < y
  0<y = <-≤-trans 0<x x≤y

  0≤iy : 0# ≤ iy
  0≤iy = <⇒≤ (0<⇒0<⁻¹ 0<y q)

  iy≈ : iy ≈ ((iy * x) * ix)
  iy≈ = trans (sym (*-identityʳ iy))
       (trans (*-cong refl (sym (⁻¹-inverse p)))
              (sym (*-assoc iy x ix)))

  bx≤1 : (iy * x) ≤ 1#
  bx≤1 = ≤-respˡ-≈ (*-comm x iy) (≤-respʳ-≈ (⁻¹-inverse q) (*-mono-≤-nonneg 0≤iy x≤y))

x≤x+y : ∀ {x y} → 0# ≤ y → x ≤ (x + y)
x≤x+y {x} {y} 0≤y = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤y)

x-y≤x : ∀ {x y} → 0# ≤ y → (x - y) ≤ x
x-y≤x {x} {y} 0≤y =
  ≤-respʳ-≈ (+-identityʳ x)
    (+-mono-≤ˡ x (≤-respˡ-≈ (solve 1 (λ Y → (con (+ 0) :- Y) := (:- Y)) refl y) (≤⇒-≤0 0≤y)))

x-y≤x-z+c : ∀ {x y z c} → z ≤ (y + c) → (x - y) ≤ ((x - z) + c)
x-y≤x-z+c {x} {y} {z} {c} h =
  +-reflects-≤ y
    (≤-respˡ-≈ (sym (x-y+y≈x x y))
      (≤-respʳ-≈ (solve 4 (λ x y z c → ((x :- z) :+ (y :+ c)) := (((x :- z) :+ c) :+ y)) refl x y z c)
        (≤-respˡ-≈ (x-y+y≈x x z) (+-mono-≤ˡ (x - z) h))))
