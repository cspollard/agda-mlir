{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A uniformly continuous function of tuples is bounded on the box
-- (UAT.md, phase 6, step 3): the marking argument needs F = Σⱼ mⱼ fⱼ to
-- be uniformly continuous, which needs a bound on every fⱼ.
--
--   bounded-tuple   for h : Tuple → ℕ → A with one modulus ω for all
--                   tokens j < n (est), there is K with ∣ h Z j ∣ ≤ K
--                   for every Z in the box and j < n.
--
-- As UAT.Poly.Bernstein.bounded, for tuples and general boxes: a chain
-- from the constant tuple l to Z in 1 + ω 0 ⊗ K′ steps of size at most
-- 1/[1+ ω 0 ] each, p k = l + (k·δ)·(Z − l), with K′ + 1 ≥ every width.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Transformer.Bounded
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; *-mono-≤-nonneg; +-mono-≤-≤; -‿anti-≤; 0≤+0≤)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣+∣≤; ∣∣≤-nonneg; 0≤∣x∣; ∣∣≤-resp-≈; ≤⇒0≤-; 0≤-⇒≤; 0≤*0≤; *-mono-≤ˡ; x≤∣x∣; -x≤∣x∣; ∣∣≤-intro)
open import Upstream.Field.Abs F L using (0≤⇒∣x∣≈x; ≈0⇒∣∣≤)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; 0≤1/[1+]; 1/[1+]≤1; 1/[1+]-⊗; bound-ℕ; fromℕ≤suc)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-mono<; Σ-∣∣≤; Σ-telescope)
open import Upstream.Series.Base F L using (Σ-single≤)

open import UAT.Base F L using (Point; Tuple; _∈ᵀ[_,_]; Closeᵀ)
open import UAT.Poly.Bernstein F L using (spread; spread-≥)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

bounded-tuple : IsArchimedean → ∀ n d (l u : Point) (h : Tuple → ℕ → A) (ω : ℕ → ℕ) →
  (∀ m X Y → _∈ᵀ[_,_] {n} {d} X l u → _∈ᵀ[_,_] {n} {d} Y l u → Closeᵀ n d 1/[1+ ω m ] X Y →
     ∀ j → j ℕ.< n → ∣ h X j - h Y j ∣ ≤ 1/[1+ m ]) →
  Σ[ K ∈ ℕ ] (∀ Z → _∈ᵀ[_,_] {n} {d} Z l u → ∀ j → j ℕ.< n → ∣ h Z j ∣ ≤ fromℕ K)
bounded-tuple arch n d l u h ω est = proj₁ (bound-ℕ arch R) , bound
  where
  K′ : ℕ
  K′ = proj₁ (bound-ℕ arch (spread d l u))

  w : ℕ
  w = ω 0 ⊗ K′

  m : ℕ
  m = suc w

  δ : A
  δ = 1/[1+ w ]

  0≤δ : 0# ≤ δ
  0≤δ = 0≤1/[1+] w

  Lt : Tuple
  Lt _ = l

  R : A
  R = (((Σ[< n ] λ j → ∣ h Lt j ∣) + 1#) + (Σ[< m ] λ _ → 1#)) + 1#

  width : ∀ e → e ℕ.< d → (u e - l e) ≤ fromℕ (suc K′)
  width e e<d = ≤-trans (spread-≥ d l u e e<d)
                  (≤-trans (proj₂ (bound-ℕ arch (spread d l u))) (fromℕ-mono-≤ (ℕP.n≤1+n K′)))

  bound : ∀ Z → _∈ᵀ[_,_] {n} {d} Z l u → ∀ j → j ℕ.< n → ∣ h Z j ∣ ≤ fromℕ (proj₁ (bound-ℕ arch R))
  bound Z Z∈ j j<n = ≤-trans total (proj₂ (bound-ℕ arch R))
    where
    p : ℕ → Tuple
    p k i e = l e + ((fromℕ k * δ) * (Z i e - l e))

    lo : ∀ i e → i ℕ.< n → e ℕ.< d → 0# ≤ (Z i e - l e)
    lo i e i<n e<d = ≤⇒0≤- (_∈[_,_].lo (Z∈ i i<n e e<d))

    0≤t : ∀ k → 0# ≤ (fromℕ k * δ)
    0≤t k = 0≤*0≤ (0≤fromℕ k) 0≤δ

    t≤1 : ∀ k → k ℕ.≤ m → (fromℕ k * δ) ≤ 1#
    t≤1 k k≤m = ≤-respʳ-≈ (1/[1+]-inverse w) (*-mono-≤-nonneg 0≤δ (fromℕ-mono-≤ k≤m))

    p∈ : ∀ k → k ℕ.≤ m → _∈ᵀ[_,_] {n} {d} (p k) l u
    p∈ k k≤m i i<n e e<d = mk∈ lower upper
      where
      lower : l e ≤ p k i e
      lower = ≤-respˡ-≈ (+-identityʳ (l e)) (+-mono-≤ˡ (l e) (0≤*0≤ (0≤t k) (lo i e i<n e<d)))
      upper : p k i e ≤ u e
      upper = ≤-trans (0≤-⇒≤ (≤-respʳ-≈ (solve 3 (λ t z l′ → (con (+ 1) :- t) :* (z :- l′)
                                                              := z :- (l′ :+ (t :* (z :- l′))))
                                                refl (fromℕ k * δ) (Z i e) (l e))
                               (0≤*0≤ (≤⇒0≤- (t≤1 k k≤m)) (lo i e i<n e<d))))
                      (_∈[_,_].hi (Z∈ i i<n e e<d))

    Lt∈ᵀ : _∈ᵀ[_,_] {n} {d} Lt l u
    Lt∈ᵀ i i<n e e<d = mk∈ ≤-refl (≤-trans (_∈[_,_].lo (Z∈ i i<n e e<d)) (_∈[_,_].hi (Z∈ i i<n e e<d)))

    ≤1 : ∀ {x} → x ≤ 1/[1+ 0 ] → x ≤ 1#
    ≤1 le = ≤-trans le (1/[1+]≤1 0)

    c₀ : ∣ h (p 0) j - h Lt j ∣ ≤ 1#
    c₀ = ≤1 (est 0 (p 0) Lt (p∈ 0 z≤n) Lt∈ᵀ (λ i i<n e e<d →
           ≈0⇒∣∣≤ (solve 3 (λ t z l′ → (l′ :+ ((con (+ 0) :* t) :* (z :- l′))) :- l′ := con (+ 0))
                           refl δ (Z i e) (l e)) (0≤1/[1+] (ω 0))) j j<n)

    tm : (fromℕ m * δ) ≈ 1#
    tm = 1/[1+]-inverse w

    cₘ : ∣ h Z j - h (p m) j ∣ ≤ 1#
    cₘ = ≤1 (est 0 Z (p m) Z∈ (p∈ m ℕP.≤-refl) (λ i i<n e e<d →
           ≈0⇒∣∣≤ (trans (+-cong refl (-‿cong (+-cong refl (*-cong tm refl))))
                         (solve 2 (λ z l′ → z :- (l′ :+ (con (+ 1) :* (z :- l′))) := con (+ 0)) refl (Z i e) (l e)))
                  (0≤1/[1+] (ω 0))) j j<n)

    step : ∀ k → k ℕ.< m → ∣ h (p (suc k)) j - h (p k) j ∣ ≤ 1#
    step k k<m = ≤1 (est 0 (p (suc k)) (p k) (p∈ (suc k) k<m) (p∈ k (ℕP.<⇒≤ k<m)) (λ i i<n e e<d →
      ∣∣≤-resp-≈ (sym (solve 4 (λ J δ′ z l′ → ((l′ :+ (((con (+ 1) :+ J) :* δ′) :* (z :- l′)))
                                               :- (l′ :+ ((J :* δ′) :* (z :- l′)))) := δ′ :* (z :- l′))
                                refl (fromℕ k) δ (Z i e) (l e)))
        (≤-respʳ-≈ (trans (*-comm δ _) (1/[1+]-⊗ (ω 0) K′))
          (≤-respˡ-≈ (sym (0≤⇒∣x∣≈x (0≤*0≤ 0≤δ (lo i e i<n e<d))))
            (*-mono-≤ˡ 0≤δ (≤-trans (+-mono-≤ (- l e) (_∈[_,_].hi (Z∈ i i<n e e<d))) (width e e<d)))))) j j<n)

    tele : ∣ h (p m) j - h (p 0) j ∣ ≤ (Σ[< m ] λ _ → 1#)
    tele = ∣∣≤-resp-≈ (Σ-telescope (λ k → h (p k) j) m)
             (≤-trans (Σ-∣∣≤ _ m) (Σ-mono< m step))

    split : (((h Lt j + (h (p 0) j - h Lt j)) + (h (p m) j - h (p 0) j)) + (h Z j - h (p m) j)) ≈ h Z j
    split = solve 4 (λ a b c e → ((a :+ (b :- a)) :+ (c :- b)) :+ (e :- c) := e)
                  refl (h Lt j) (h (p 0) j) (h (p m) j) (h Z j)

    total : ∣ h Z j ∣ ≤ R
    total = ∣∣≤-resp-≈ split
              (∣+∣≤ (∣+∣≤ (∣+∣≤ (Σ-single≤ n j (λ i _ → 0≤∣x∣ (h Lt i)) j<n) c₀) tele) cₘ)

------------------------------------------------------------------------
-- The points of a box are bounded

box-bound : IsArchimedean → ∀ d (l u : Point) →
            Σ[ K ∈ ℕ ] (∀ e → e ℕ.< d → ∀ x → x ∈[ l e , u e ] → ∣ x ∣ ≤ fromℕ K)
box-bound arch d l u = proj₁ (bound-ℕ arch R) , bound
  where
  R : A
  R = Σ[< d ] λ e → (∣ l e ∣ + ∣ u e ∣)

  bound : ∀ e → e ℕ.< d → ∀ x → x ∈[ l e , u e ] → ∣ x ∣ ≤ fromℕ (proj₁ (bound-ℕ arch R))
  bound e e<d x x∈ = ≤-trans (∣∣≤-intro up down) (≤-trans (Σ-single≤ d e (λ i _ → 0≤+0≤ (0≤∣x∣ (l i)) (0≤∣x∣ (u i))) e<d)
                                                            (proj₂ (bound-ℕ arch R)))
    where
    up : x ≤ (∣ l e ∣ + ∣ u e ∣)
    up = ≤-trans (≤-trans (_∈[_,_].hi x∈) (x≤∣x∣ (u e)))
           (≤-respʳ-≈ (+-comm (∣ u e ∣) (∣ l e ∣)) (≤-respˡ-≈ (+-identityʳ (∣ u e ∣)) (+-mono-≤-≤ {∣ u e ∣} {∣ u e ∣} ≤-refl (0≤∣x∣ (l e)))))
    down : (- x) ≤ (∣ l e ∣ + ∣ u e ∣)
    down = ≤-trans (≤-trans (-‿anti-≤ (_∈[_,_].lo x∈)) (-x≤∣x∣ (l e)))
           (≤-respˡ-≈ (+-identityʳ (∣ l e ∣)) (+-mono-≤-≤ {∣ l e ∣} {∣ l e ∣} ≤-refl (0≤∣x∣ (u e))))
