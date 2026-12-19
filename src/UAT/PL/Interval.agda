{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Piecewise-linear interpolation on a uniform grid (UAT.md, phase 1).
--
-- The grid starts at l with step h = 1/[1+ M ] and has N = suc N′
-- segments:
--
--   t k        = l + k·h
--   ramp k a   = relu (a − t k) − relu (a − t (k+1))      (∈ [0, h])
--   D k        = (v (k+1) − v k) · (1 + M)                (a slope)
--   interp a   = v 0 + Σ_{k<N} D k · ramp k a
--
-- for values v k (the target at the clamped grid points, in
-- UAT.ReLU.Interval).  There is no division: 1/h is the natural
-- number 1 + M.  On the segment t j ≤ a ≤ t (j+1) the ramps below j
-- are full (h), those above are empty, so
--
--   interp-seg   interp a ≈ v j + (v (j+1) − v j) · ρ,
--                ρ = (1 + M)·(a − t j) ∈ [0, 1]
--
-- and the interpolation error is a convex combination of the errors at
-- the two ends:
--
--   bound   l ≤ a ≤ u ≤ t N, and ∣ F − v k ∣ ≤ ε whenever the clamped
--           grid point t k ⊓ u is within h of a, give ∣ F − interp a ∣ ≤ ε.
--
-- Which segment a lies in is not decidable; it is found under a double
-- negation (locate), which the goal, a ≤ and so a negation, absorbs
-- (UAT.md §1, "Case splits on the order").
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.PL.Interval
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_) renaming (_×_ to _∧_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Negation.Core using (¬_)
import Relation.Binary.PropositionalEquality.Core as ≡

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Field.Abs F L
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; x⊓y≤x; x⊓y≤y)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub; ⊓-glb)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-zero; Σ-split; Σ-telescope; Σ-≡)

open import UAT.Net.Shallow F L using (relu)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Lattice facts

relu-pos : ∀ {y} → 0# ≤ y → relu y ≈ y
relu-pos {y} 0≤y = ≤-antisym′ (⊔-lub ≤-refl 0≤y) (x≤x⊔y y 0#)

relu-neg : ∀ {y} → y ≤ 0# → relu y ≈ 0#
relu-neg {y} y≤0 = ≤-antisym′ (⊔-lub y≤0 ≤-refl) (y≤x⊔y y 0#)

⊓-≤ : ∀ {x y} → x ≤ y → (x ⊓ y) ≈ x
⊓-≤ {x} {y} x≤y = ≤-antisym′ (x⊓y≤x x y) (⊓-glb ≤-refl x≤y)

≤⇒-≤0 : ∀ {x y} → x ≤ y → (x - y) ≤ 0#
≤⇒-≤0 {x} {y} x≤y = ≤-respʳ-≈ (-‿inverseʳ y) (+-mono-≤ (- y) x≤y)

------------------------------------------------------------------------
-- Double negation, for ≤ goals

¬¬_ : ∀ {p} → Set p → Set p
¬¬ P = ¬ ¬ P

¬¬-bind : ∀ {p q} {P : Set p} {Q : Set q} → ¬¬ P → (P → ¬¬ Q) → ¬¬ Q
¬¬-bind nnp f k = nnp (λ p → f p k)

¬¬-return : ∀ {p} {P : Set p} → P → ¬¬ P
¬¬-return p k = k p

-- Excluded middle for the order, under ¬¬.
¬¬-split : ∀ x y → ¬¬ (x ≤ y ⊎ y < x)
¬¬-split x y k = k (inj₁ (λ y<x → k (inj₂ y<x)))

-- A ≤ goal is a negation, so it may use a ¬¬ hypothesis.
¬¬-≤ : ∀ {p} {P : Set p} {x y} → ¬¬ P → (P → x ≤ y) → x ≤ y
¬¬-≤ nnp f y<x = nnp (λ p → f p y<x)

------------------------------------------------------------------------
-- The grid

module Grid (l u : A) (M N′ : ℕ) (v : ℕ → A) where

  N : ℕ
  N = suc N′

  h s : A
  h = 1/[1+ M ]
  s = fromℕ (suc M)

  s*h : (s * h) ≈ 1#
  s*h = 1/[1+]-inverse M

  0≤h : 0# ≤ h
  0≤h = 0≤1/[1+] M

  0≤s : 0# ≤ s
  0≤s = 0≤fromℕ (suc M)

  t : ℕ → A
  t k = l + (fromℕ k * h)

  ramp : ℕ → A → A
  ramp k x = relu (x - t k) - relu (x - t (suc k))

  D : ℕ → A
  D k = (v (suc k) - v k) * s

  interp : A → A
  interp x = v 0 + (Σ[< N ] λ k → D k * ramp k x)

  t-0 : t 0 ≈ l
  t-0 = solve 2 (λ l h → l :+ con (+ 0) :* h := l) refl l h

  t-suc : ∀ k → t (suc k) ≈ (t k + h)
  t-suc k = solve 3 (λ l fk h → l :+ (con (+ 1) :+ fk) :* h := (l :+ fk :* h) :+ h)
                    refl l (fromℕ k) h

  t-mono : ∀ {m n} → m ℕ.≤ n → t m ≤ t n
  t-mono m≤n = +-mono-≤ˡ l (*-mono-≤-nonneg 0≤h (fromℕ-mono-≤ m≤n))

  -- t (suc k) is at most h above any point at or above t k.
  t-suc-≤ : ∀ {k x} → t k ≤ x → t (suc k) ≤ (x + h)
  t-suc-≤ {k} {x} tk≤x = ≤-respˡ-≈ (sym (t-suc k)) (+-mono-≤ h tk≤x)

  -- Below t (suc k), a point is at most h above t k.
  -≤h : ∀ {k y} → y ≤ t (suc k) → (y - t k) ≤ h
  -≤h {k} {y} y≤tk1 =
    ≤-respʳ-≈ (trans (+-cong (t-suc k) refl) (solve 2 (λ tk h → (tk :+ h) :- tk := h) refl (t k) h))
              (+-mono-≤ (- t k) y≤tk1)

  ----------------------------------------------------------------------
  -- Ramps

  ramp-full : ∀ {k x} → t (suc k) ≤ x → ramp k x ≈ h
  ramp-full {k} {x} tk1≤x =
    trans (+-cong (relu-pos (≤⇒0≤- tk≤x)) (-‿cong (relu-pos (≤⇒0≤- tk1≤x))))
          (trans (-‿cong-ish) (solve 3 (λ x tk h → (x :- tk) :- (x :- (tk :+ h)) := h)
                                        refl x (t k) h))
    where
    tk≤x : t k ≤ x
    tk≤x = ≤-trans (t-mono (ℕP.n≤1+n k)) tk1≤x
    -‿cong-ish : ((x - t k) - (x - t (suc k))) ≈ ((x - t k) - (x - (t k + h)))
    -‿cong-ish = +-cong refl (-‿cong (+-cong refl (-‿cong (t-suc k))))

  ramp-zero : ∀ {k x} → x ≤ t k → ramp k x ≈ 0#
  ramp-zero {k} {x} x≤tk =
    trans (+-cong (relu-neg (≤⇒-≤0 x≤tk)) (-‿cong (relu-neg (≤⇒-≤0 x≤tk1))))
          (-‿inverseʳ 0#)
    where
    x≤tk1 : x ≤ t (suc k)
    x≤tk1 = ≤-trans x≤tk (t-mono (ℕP.n≤1+n k))

  ramp-mid : ∀ {k x} → t k ≤ x → x ≤ t (suc k) → ramp k x ≈ (x - t k)
  ramp-mid {k} {x} tk≤x x≤tk1 =
    trans (+-cong (relu-pos (≤⇒0≤- tk≤x)) (-‿cong (relu-neg (≤⇒-≤0 x≤tk1))))
          (solve 1 (λ y → y :- con (+ 0) := y) refl (x - t k))

  ----------------------------------------------------------------------
  -- Locating a point on the grid

  locate : ∀ {x} m → l ≤ x → x ≤ t (suc m) →
           ¬¬ (Σ[ j ∈ ℕ ] (j ℕ.≤ m ∧ (t j ≤ x ∧ x ≤ t (suc j))))
  locate zero    l≤x x≤t1 = ¬¬-return (0 , z≤n , ≤-respˡ-≈ (sym t-0) l≤x , x≤t1)
  locate {x} (suc m) l≤x x≤t =
    ¬¬-bind (¬¬-split x (t (suc m))) step
    where
    step : x ≤ t (suc m) ⊎ t (suc m) < x →
           ¬¬ (Σ[ j ∈ ℕ ] (j ℕ.≤ suc m ∧ (t j ≤ x ∧ x ≤ t (suc j))))
    step (inj₁ x≤tm) =
      ¬¬-bind (locate m l≤x x≤tm) λ { (j , j≤m , p) → ¬¬-return (j , ℕP.m≤n⇒m≤1+n j≤m , p) }
    step (inj₂ tm<x) = ¬¬-return (suc m , ℕP.≤-refl , <⇒≤ tm<x , x≤t)

  ----------------------------------------------------------------------
  -- The interpolant on a segment

  module Segment {x j} (j≤N′ : j ℕ.≤ N′) (tj≤x : t j ≤ x) (x≤tj1 : x ≤ t (suc j)) where

    ρ : A
    ρ = s * (x - t j)

    private
      term : ℕ → A
      term k = D k * ramp k x

      r : ℕ
      r = N′ ∸ j

      N≡ : suc j ℕ.+ r ≡.≡ N
      N≡ = ≡.cong suc (ℕP.m+[n∸m]≡n j≤N′)

      -- Below j: the slope times h is the step of v.
      below : ∀ k → k ℕ.< j → term k ≈ (v (suc k) - v k)
      below k k<j =
        trans (*-cong refl (ramp-full {k} {x} (≤-trans (t-mono k<j) tj≤x)))
              (trans (*-assoc (v (suc k) - v k) s h)
                     (trans (*-cong refl s*h) (*-identityʳ (v (suc k) - v k))))

      at : term j ≈ ((v (suc j) - v j) * ρ)
      at = trans (*-cong refl (ramp-mid {j} {x} tj≤x x≤tj1)) (*-assoc (v (suc j) - v j) s (x - t j))

      above : ∀ i → term (suc j ℕ.+ i) ≈ 0#
      above i = trans (*-cong refl (ramp-zero {suc j ℕ.+ i} {x} (≤-trans x≤tj1 (t-mono (ℕP.m≤m+n (suc j) i)))))
                      (zeroʳ (D (suc j ℕ.+ i)))

      sum : (Σ[< N ] term) ≈ ((v j - v 0) + ((v (suc j) - v j) * ρ))
      sum =
        trans (sym (Σ-≡ term N≡))
        (trans (Σ-split term (suc j) r)
        (trans (+-cong (+-cong (trans (Σ-cong< j below) (Σ-telescope v j)) at)
                       (trans (Σ-cong r above) (Σ-zero r)))
               (+-identityʳ _)))

    interp-seg : interp x ≈ (v j + ((v (suc j) - v j) * ρ))
    interp-seg =
      trans (+-cong refl sum)
            (solve 4 (λ v0 vj vj1 ρ → v0 :+ ((vj :- v0) :+ (vj1 :- vj) :* ρ)
                                      := vj :+ (vj1 :- vj) :* ρ)
                     refl (v 0) (v j) (v (suc j)) ρ)

    0≤ρ : 0# ≤ ρ
    0≤ρ = 0≤*0≤ 0≤s (≤⇒0≤- tj≤x)

    ρ≤1 : ρ ≤ 1#
    ρ≤1 = ≤-respʳ-≈ s*h (*-mono-≤ˡ 0≤s (-≤h {j} x≤tj1))

  ----------------------------------------------------------------------
  -- The error bound

  -- A convex combination of two ε-bounded errors is ε-bounded.
  convex : ∀ {ρ p q ε} → 0# ≤ ρ → ρ ≤ 1# → ∣ p ∣ ≤ ε → ∣ q ∣ ≤ ε →
           ∣ ((1# - ρ) * p) + (ρ * q) ∣ ≤ ε
  convex {ρ} {p} {q} {ε} 0≤ρ ρ≤1 p≤ q≤ =
    ≤-respʳ-≈ (solve 2 (λ ρ ε → (con (+ 1) :- ρ) :* ε :+ ρ :* ε := ε) refl ρ ε)
      (∣+∣≤ (∣*∣≤ (∣∣≤-nonneg (≤⇒0≤- ρ≤1)) p≤) (∣*∣≤ (∣∣≤-nonneg 0≤ρ) q≤))

  bound : ∀ {x Fx ε} → l ≤ x → x ≤ u → u ≤ t N →
          (∀ k → ∣ x - (t k ⊓ u) ∣ ≤ h → ∣ Fx - v k ∣ ≤ ε) →
          ∣ Fx - interp x ∣ ≤ ε
  bound {x} {Fx} {ε} l≤x x≤u u≤tN near =
    ¬¬-≤ (locate N′ l≤x (≤-trans x≤u u≤tN)) λ { (j , j≤N′ , tj≤x , x≤tj1) → seg j≤N′ tj≤x x≤tj1 }
    where
    seg : ∀ {j} → j ℕ.≤ N′ → t j ≤ x → x ≤ t (suc j) → ∣ Fx - interp x ∣ ≤ ε
    seg {j} j≤N′ tj≤x x≤tj1 =
      ∣∣≤-resp-≈ (sym split) (convex 0≤ρ ρ≤1 (near j nearj) (near (suc j) nearj1))
      where
      open Segment j≤N′ tj≤x x≤tj1

      split : (Fx - interp x) ≈ (((1# - ρ) * (Fx - v j)) + (ρ * (Fx - v (suc j))))
      split = trans (+-cong refl (-‿cong interp-seg))
                (solve 4 (λ F vj vj1 ρ → F :- (vj :+ (vj1 :- vj) :* ρ)
                                         := (con (+ 1) :- ρ) :* (F :- vj) :+ ρ :* (F :- vj1))
                         refl Fx (v j) (v (suc j)) ρ)

      -- t j ⊓ u is t j, at most h below x.
      nearj : ∣ x - (t j ⊓ u) ∣ ≤ h
      nearj = ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (⊓-≤ (≤-trans tj≤x x≤u)))))
                (∣∣≤-intro (-≤h {j} x≤tj1)
                           (≤-trans (≤-respˡ-≈ (solve 2 (λ x tj → tj :- x := :- (x :- tj)) refl x (t j))
                                               (≤⇒-≤0 tj≤x))
                                    0≤h))

      -- t (suc j) ⊓ u is at or above x, and at most h above it.
      nearj1 : ∣ x - (t (suc j) ⊓ u) ∣ ≤ h
      nearj1 = ∣∣≤-intro (≤-trans (≤⇒-≤0 x≤c) 0≤h) c-x≤h′
        where
        c : A
        c = t (suc j) ⊓ u
        x≤c : x ≤ c
        x≤c = ⊓-glb x≤tj1 x≤u
        c≤x+h : c ≤ (x + h)
        c≤x+h = ≤-trans (x⊓y≤x (t (suc j)) u) (t-suc-≤ {j} tj≤x)
        c-x≤h′ : (- (x - c)) ≤ h
        c-x≤h′ = ≤-respˡ-≈ (solve 2 (λ x c → c :- x := :- (x :- c)) refl x c)
                   (≤-respʳ-≈ (x+y-y≈x′) (+-mono-≤ (- x) c≤x+h))
          where
          x+y-y≈x′ : ((x + h) - x) ≈ h
          x+y-y≈x′ = solve 2 (λ x h → (x :+ h) :- x := h) refl x h
