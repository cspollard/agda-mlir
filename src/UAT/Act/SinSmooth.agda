{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- sin and cos are universal activations (UAT.md, phase 7, step 9), by
-- UAT.Act.Smooth.  The derivatives cycle,
--
--   sin, cos, − sin, − cos, sin, …            (cyc 0, cyc 1, …)
--
-- (agda-reals' Derivative.Trig on every interval, and the rule for the
-- negative), and all of them are apart from 0 at the one point q = ½:
--
--   sin q ≥ q − q² = q² > 0       from ∣ sin h − h ∣ ≤ h² (∣ h ∣ ≤ 1)
--   cos q ≥ 1 − q² ≥ 1 − q = q > 0   from ∣ cos h − 1 ∣ ≤ h²
--
-- (q + q = 1), so the point does not depend on k.
--
--   sin-uat, cos-uat   (IsArchimedean as the module argument) →
--                      ∀ d l u → Shallow-UAT sin d l u, and cos
--                      (for an IsTrig sin cos; no completeness)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

module UAT.Act.SinSmooth
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {sin cos : Op₁ A} (T : IsTrig F L sin cos) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open IsTrig T using (sin-cong; cos-cong; sin-small; cos-small)
open import Data.Real.Abstract.Field.Properties F
  using (0<+0<; 0<⇒#0; 0<⇒0<⁻¹; ⁻¹-inverse; _⁻¹[_]; +-mono-<ˡ; *-mono-<-pos; -‿involutive; x<y⇔0<y-x)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-nonneg; ∣∣≤-upper; ≤⇒0≤-; 0≤-⇒≤)
open import Data.Real.Abstract.Derivative.Base F L using (IsDerivative)
open import Data.Real.Abstract.Derivative.Rules F L using (derivative-neg; derivative-resp-f′)
open import Data.Real.Abstract.Derivative.Trig T using (sin-derivative; cos-derivative)

open import Function.Bundles using (module Equivalence)
open import Upstream.Field.Properties F using (0<*0<)

open import UAT.Act.Base F L using (Fun; Cong; Shallow-UAT)
open import UAT.Act.Smooth F L using (SmoothNonPoly; smooth-nonpoly-∞; smooth-uat)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The cycle of derivatives

cyc : ℕ → Fun
cyc 0                         = sin
cyc 1                         = cos
cyc 2                         = λ x → - sin x
cyc 3                         = λ x → - cos x
cyc (suc (suc (suc (suc n)))) = cyc n

module _ (arch : IsArchimedean) where

  cyc-derivative : ∀ i l u → IsDerivative l u (cyc i) (cyc (suc i))
  cyc-derivative 0 l u = sin-derivative arch l u
  cyc-derivative 1 l u = cos-derivative arch l u
  cyc-derivative 2 l u = derivative-neg (sin-derivative arch l u)
  cyc-derivative 3 l u =
    derivative-resp-f′ (λ x _ → -‿involutive (sin x)) (derivative-neg (cos-derivative arch l u))
  cyc-derivative (suc (suc (suc (suc n)))) l u = cyc-derivative n l u

------------------------------------------------------------------------
-- The point q = ½, where every derivative is apart from 0

private
  two : A
  two = 1# + 1#

  0<two : 0# < two
  0<two = 0<+0< 0<1 0<1

  q : A
  q = two ⁻¹[ 0<⇒#0 0<two ]

  0<q : 0# < q
  0<q = 0<⇒0<⁻¹ 0<two _

  q+q : (q + q) ≈ 1#
  q+q = trans (solve 1 (λ q → q :+ q := (con (+ 1) :+ con (+ 1)) :* q) refl q) (⁻¹-inverse (0<⇒#0 0<two))

  q<1 : q < 1#
  q<1 = <-respʳ-≈ q+q (<-respˡ-≈ (+-identityʳ q) (+-mono-<ˡ q 0<q))

  A² : A
  A² = q * q

  A²<q : A² < q
  A²<q = <-respʳ-≈ (*-identityˡ q) (*-mono-<-pos 0<q q<1)

  ∣q∣≤1 : ∣ q ∣ ≤ 1#
  ∣q∣≤1 = ≤-trans (∣∣≤-nonneg (<⇒≤ 0<q)) (<⇒≤ q<1)

  0<sin-q : 0# < sin q
  0<sin-q = <-≤-trans (Equivalence.to x<y⇔0<y-x A²<q) (0≤-⇒≤ (≤-respʳ-≈ eq (≤⇒0≤- h)))
    where
    h : (- (sin q - q)) ≤ A²
    h = ∣∣≤-upper (sin-small q ∣q∣≤1)
    eq : (A² - (- (sin q - q))) ≈ (sin q - (q - A²))
    eq = solve 3 (λ a s q → a :- (:- (s :- q)) := s :- (q :- a)) refl A² (sin q) q

  0<cos-q : 0# < cos q
  0<cos-q = <-≤-trans (Equivalence.to x<y⇔0<y-x (<-trans A²<q q<1)) (0≤-⇒≤ (≤-respʳ-≈ eq (≤⇒0≤- h)))
    where
    h : (- (cos q - 1#)) ≤ A²
    h = ∣∣≤-upper (cos-small q ∣q∣≤1)
    eq : (A² - (- (cos q - 1#))) ≈ (cos q - (1# - A²))
    eq = solve 2 (λ a c → a :- (:- (c :- con (+ 1))) := c :- (con (+ 1) :- a)) refl A² (cos q)

  neg-#0 : ∀ {x} → x # 0# → (- x) # 0#
  neg-#0 p = invertible⇒# (trans (solve 2 (λ x y → (:- x) :* (:- y) := x :* y) refl _ (proj₁ (#⇒invertible p)))
                                 (proj₂ (#⇒invertible p)))

  nz : ∀ k → cyc k q # 0#
  nz 0 = 0<⇒#0 0<sin-q
  nz 1 = 0<⇒#0 0<cos-q
  nz 2 = neg-#0 (0<⇒#0 0<sin-q)
  nz 3 = neg-#0 (0<⇒#0 0<cos-q)
  nz (suc (suc (suc (suc n)))) = nz n

------------------------------------------------------------------------
-- Universality

module _ (arch : IsArchimedean) where

  sin-nonpoly : SmoothNonPoly sin
  sin-nonpoly = smooth-nonpoly-∞ cyc q ≡.refl (cyc-derivative arch) nz

  cos-nonpoly : SmoothNonPoly cos
  cos-nonpoly = smooth-nonpoly-∞ (λ k → cyc (suc k)) q ≡.refl (λ i → cyc-derivative arch (suc i)) (λ k → nz (suc k))

  sin-uat : ∀ d l u → Shallow-UAT sin d l u
  sin-uat = smooth-uat arch sin sin-cong sin-nonpoly

  cos-uat : ∀ d l u → Shallow-UAT cos d l u
  cos-uat = smooth-uat arch cos cos-cong cos-nonpoly
