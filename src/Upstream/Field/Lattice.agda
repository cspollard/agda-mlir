{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Field.Lattice
-- (UPSTREAM.md).  Same parameters as the target module.  Max and min
-- through x ⊔ 0, which is how ReLU networks compute them:
--
--   x⊔0-[-x]⊔0   x ⊔ 0 − (− x) ⊔ 0 ≈ x
--   x+[y-x]⊔0    x + (y − x) ⊔ 0 ≈ x ⊔ y
--   x-[x-y]⊔0    x − (x − y) ⊔ 0 ≈ x ⊓ y
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Field.Lattice
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (⊔-cong; ⊓-cong)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-comm; ⊓-comm)
open import Data.Real.Abstract.Field.Lattice F L using (⊔-+-distribʳ; ⊓-+-distribʳ; -‿⊔)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

-- (y − x) + x ≈ y and 0 + x ≈ x
private
  cancel : ∀ x y → ((y - x) + x) ≈ y
  cancel x y = solve 2 (λ x y → (y :- x) :+ x := y) refl x y

x+[y-x]⊔0 : ∀ x y → (x + ((y - x) ⊔ 0#)) ≈ (x ⊔ y)
x+[y-x]⊔0 x y =
  trans (+-comm x _)
  (trans (sym (⊔-+-distribʳ (y - x) 0# x))
  (trans (⊔-cong (cancel x y) (+-identityˡ x)) (⊔-comm y x)))

x⊔0-[-x]⊔0 : ∀ x → ((x ⊔ 0#) - ((- x) ⊔ 0#)) ≈ x
x⊔0-[-x]⊔0 x =
  trans (+-cong (trans (sym s) (⊔-+-distribʳ (- x) 0# x)) refl)
        (solve 2 (λ x n → (n :+ x) :- n := x) refl x ((- x) ⊔ 0#))
  where
  s : (((- x) + x) ⊔ (0# + x)) ≈ (x ⊔ 0#)
  s = trans (⊔-cong (-‿inverseˡ x) (+-identityˡ x)) (⊔-comm 0# x)

x-[x-y]⊔0 : ∀ x y → (x - ((x - y) ⊔ 0#)) ≈ (x ⊓ y)
x-[x-y]⊔0 x y =
  trans (+-cong refl (-‿⊔ (x - y) 0#))
  (trans (+-comm x _)
  (trans (sym (⊓-+-distribʳ (- (x - y)) (- 0#) x))
  (trans (⊓-cong (solve 2 (λ x y → (:- (x :- y)) :+ x := y) refl x y)
                 (solve 1 (λ x → (:- con (+ 0)) :+ x := x) refl x))
         (⊓-comm y x))))
