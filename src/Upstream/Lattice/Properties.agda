{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Lattice.Properties
-- (UPSTREAM.md).  Same parameter as the target module.
--
--   x≤y⇒x⊔y≈y, y≤x⇒x⊔y≈x, x≤y⇒x⊓y≈x, y≤x⇒x⊓y≈y
--   ⊔-mono-≤, ⊓-mono-≤   monotone in both arguments
--             a join (meet) of comparable elements is the larger
--             (smaller) one
--   ⊔-unique  an upper bound of x and y below every strict upper bound
--             of both is x ⊔ y (joins are unique)
------------------------------------------------------------------------

open import Algebra.Core using (Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Lattice.Properties
  {a ℓ ℓ₂} {A : Set a} {_≈_ : Rel A ℓ} {_<_ : Rel A ℓ₂} {_⊔_ _⊓_ : Op₂ A}
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open IsPseudoOrderedLattice L
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub; ⊓-glb)

x≤y⇒x⊔y≈y : ∀ {x y} → x ≤ y → (x ⊔ y) ≈ y
x≤y⇒x⊔y≈y {x} {y} x≤y = ≤-antisym′ (⊔-lub x≤y ≤-refl) (y≤x⊔y x y)

y≤x⇒x⊔y≈x : ∀ {x y} → y ≤ x → (x ⊔ y) ≈ x
y≤x⇒x⊔y≈x {x} {y} y≤x = ≤-antisym′ (⊔-lub ≤-refl y≤x) (x≤x⊔y x y)

x≤y⇒x⊓y≈x : ∀ {x y} → x ≤ y → (x ⊓ y) ≈ x
x≤y⇒x⊓y≈x {x} {y} x≤y = ≤-antisym′ (x⊓y≤x x y) (⊓-glb ≤-refl x≤y)

y≤x⇒x⊓y≈y : ∀ {x y} → y ≤ x → (x ⊓ y) ≈ y
y≤x⇒x⊓y≈y {x} {y} y≤x = ≤-antisym′ (x⊓y≤y x y) (⊓-glb y≤x ≤-refl)

⊔-unique : ∀ {x y m} → x ≤ m → y ≤ m → (∀ {z} → x < z → y < z → m < z) → m ≈ (x ⊔ y)
⊔-unique {x} {y} {m} x≤m y≤m least = ≤-antisym′
  (λ j<m → irrefl Eq.refl (least (≤-<-trans (x≤x⊔y x y) j<m) (≤-<-trans (y≤x⊔y x y) j<m)))
  (⊔-lub x≤m y≤m)

⊔-mono-≤ : ∀ {x y u v} → x ≤ y → u ≤ v → (x ⊔ u) ≤ (y ⊔ v)
⊔-mono-≤ {x} {y} {u} {v} x≤y u≤v = ⊔-lub (≤-trans x≤y (x≤x⊔y y v)) (≤-trans u≤v (y≤x⊔y y v))

⊓-mono-≤ : ∀ {x y u v} → x ≤ y → u ≤ v → (x ⊓ u) ≤ (y ⊓ v)
⊓-mono-≤ {x} {y} {u} {v} x≤y u≤v = ⊓-glb (≤-trans (x⊓y≤x x u) x≤y) (≤-trans (x⊓y≤y x u) u≤v)
