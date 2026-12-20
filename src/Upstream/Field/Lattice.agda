{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Field.Lattice
-- (UPSTREAM.md).  Same parameters as the target module.  Max and min
-- through x ⊔ 0, which is how ReLU networks compute them:
--
--   x⊔0-[-x]⊔0   x ⊔ 0 − (− x) ⊔ 0 ≈ x
--   [-x]⊔0       (− x) ⊔ 0 ≈ x ⊔ 0 − x
--   [c*x]⊔0      (c · x) ⊔ 0 ≈ c · (x ⊔ 0), for 0 ≤ c
--   x+[y-x]⊔0    x + (y − x) ⊔ 0 ≈ x ⊔ y
--   x-[x-y]⊔0    x − (x − y) ⊔ 0 ≈ x ⊓ y
--   x-x⊓y        x − x ⊓ y ≈ (x − y) ⊔ 0
--   [x⊔0-c]⊔0    ((x ⊔ 0) − c) ⊔ 0 ≈ (x − c) ⊔ 0, for 0 ≤ c
--   cut-⊔0       for t ≤ t′, the length of [a, b) ∩ [t, t′) is the
--                difference of the lengths of [a, b) ∩ (−∞, t′) and
--                [a, b) ∩ (−∞, t), lengths written (q − p) ⊔ 0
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
open import Relation.Binary.Bundles using (Setoid)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (⊔-cong; ⊓-cong; y≤x⊔y)
open import Data.Real.Abstract.Lattice.Properties L
  using (⊔-comm; ⊓-comm; ⊔-assoc; ⊓-assoc; ⊔-distribʳ-⊓)
open import Upstream.Field.Properties F using (≤⇒-≤0)
open import Upstream.Lattice.Properties L using (x≤y⇒x⊔y≈y; y≤x⇒x⊓y≈y)
open import Data.Real.Abstract.Field.Lattice F L using (⊔-+-distribʳ; ⊓-+-distribʳ; -‿⊔; ⊔-*-distribʳ-nonneg)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  S : Setoid a ℓ
  S = record { isEquivalence = isEquivalence }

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

[-x]⊔0 : ∀ x → ((- x) ⊔ 0#) ≈ ((x ⊔ 0#) - x)
[-x]⊔0 x =
  trans (sym (solve 2 (λ r n → r :- (r :- n) := n) refl (x ⊔ 0#) ((- x) ⊔ 0#)))
        (+-cong refl (-‿cong (x⊔0-[-x]⊔0 x)))

[c*x]⊔0 : ∀ {c} → 0# ≤ c → ∀ x → ((c * x) ⊔ 0#) ≈ (c * (x ⊔ 0#))
[c*x]⊔0 {c} 0≤c x =
  trans (⊔-cong (*-comm c x) (sym (zeroˡ c)))
  (trans (sym (⊔-*-distribʳ-nonneg 0≤c x 0#)) (*-comm (x ⊔ 0#) c))

x-[x-y]⊔0 : ∀ x y → (x - ((x - y) ⊔ 0#)) ≈ (x ⊓ y)
x-[x-y]⊔0 x y =
  trans (+-cong refl (-‿⊔ (x - y) 0#))
  (trans (+-comm x _)
  (trans (sym (⊓-+-distribʳ (- (x - y)) (- 0#) x))
  (trans (⊓-cong (solve 2 (λ x y → (:- (x :- y)) :+ x := y) refl x y)
                 (solve 1 (λ x → (:- con (+ 0)) :+ x := x) refl x))
         (⊓-comm y x))))

x-x⊓y : ∀ x y → (x - (x ⊓ y)) ≈ ((x - y) ⊔ 0#)
x-x⊓y x y =
  trans (+-cong refl (-‿cong (sym (x-[x-y]⊔0 x y))))
        (solve 2 (λ x r → x :- (x :- r) := r) refl x ((x - y) ⊔ 0#))

[x⊔0-c]⊔0 : ∀ {c} → 0# ≤ c → ∀ x → (((x ⊔ 0#) - c) ⊔ 0#) ≈ ((x - c) ⊔ 0#)
[x⊔0-c]⊔0 {c} 0≤c x =
  trans (⊔-cong (trans (sym (⊔-+-distribʳ x 0# (- c))) (⊔-cong refl (+-identityˡ (- c)))) refl)
  (trans (⊔-assoc (x - c) (- c) 0#)
         (⊔-cong refl (x≤y⇒x⊔y≈y -c≤0)))
  where
  -c≤0 : (- c) ≤ 0#
  -c≤0 = ≤-respˡ-≈ (+-identityˡ (- c)) (≤⇒-≤0 0≤c)

cut-⊔0 : ∀ {t t′} → t ≤ t′ → ∀ a b →
         (((b ⊓ t′) - (a ⊔ t)) ⊔ 0#) ≈ ((((t′ ⊓ b) - a) ⊔ 0#) - (((t ⊓ b) - a) ⊔ 0#))
cut-⊔0 {t} {t′} t≤t′ a b = begin
  ((p - (a ⊔ t)) ⊔ 0#)              ≈⟨ ⊔-cong lhs refl ⟩
  ((u - c) ⊔ 0#)                    ≈⟨ [x⊔0-c]⊔0 (y≤x⊔y w 0#) u ⟨
  (((u ⊔ 0#) - c) ⊔ 0#)             ≈⟨ x-x⊓y (u ⊔ 0#) c ⟨
  ((u ⊔ 0#) - ((u ⊔ 0#) ⊓ c))       ≈⟨ +-cong (⊔-cong (+-cong (⊓-comm b t′) refl) refl)
                                               (-‿cong (sym rhs)) ⟩
  ((((t′ ⊓ b) - a) ⊔ 0#) - (((t ⊓ b) - a) ⊔ 0#)) ∎
  where
  open import Relation.Binary.Reasoning.Setoid S

  p u w c : A
  p = b ⊓ t′
  u = p - a
  w = t - a
  c = w ⊔ 0#

  -- a ⊔ t = (t − a) ⊔ 0 + a
  a⊔t : (a ⊔ t) ≈ (c + a)
  a⊔t = trans (⊔-comm a t)
        (sym (trans (sym (⊔-+-distribʳ w 0# a))
                    (⊔-cong (solve 2 (λ t a → (t :- a) :+ a := t) refl t a) (+-identityˡ a))))

  lhs : (p - (a ⊔ t)) ≈ (u - c)
  lhs = trans (+-cong refl (-‿cong a⊔t))
              (solve 3 (λ p a c → p :- (c :+ a) := (p :- a) :- c) refl p a c)

  -- t ⊓ b = p ⊓ t, as t ≤ t′
  t⊓b : (t ⊓ b) ≈ (p ⊓ t)
  t⊓b = sym (trans (⊓-assoc b t′ t) (trans (⊓-cong refl (y≤x⇒x⊓y≈y t≤t′)) (⊓-comm b t)))

  rhs : (((t ⊓ b) - a) ⊔ 0#) ≈ ((u ⊔ 0#) ⊓ c)
  rhs = trans (⊔-cong (trans (+-cong t⊓b refl) (sym (⊓-+-distribʳ p t (- a)))) refl)
              (⊔-distribʳ-⊓ 0# u w)
