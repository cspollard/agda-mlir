{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The universal approximation theorem for deep ReLU networks on boxes
-- (UAT.md, phase 3, step 3):
--
--   relu-uat-box : IsArchimedean → ∀ d l u → DeepReLU-UAT d (suc d) l u
--
-- Every uniformly continuous f on Πᵢ<d [ l i , u i ] is approximated to
-- 1/[1+ n ] by a ReLU network with d + 1 hidden layers.  Construction,
-- with ω the modulus of f:
--
--   grid   step h = 1/[1+ ω n ]; N = K·(1 + ω n) steps per coordinate,
--          with Σᵢ ∣ u i − l i ∣ ≤ K (Archimedean), so t i N ≥ u i
--   values val v = f at the clamped vertex pt v (inside the box)
--   net    Σᵥ hat v x · val v (UAT.PL.Lattice.Hats.interp), each term
--          a network of depth d + 1 (termᵈ), summed by Σᵈ
--
-- A hat is s · relu (hi − lo), where lo is the max of 0 and the d maps
-- t i (v i) − x i, and hi the min of h and t i (v i + 1) − x i.  The
-- max and min are chains of maxᵈ and minᵈ (loᵈ, hiᵈ), which follow
-- lo and hi of UAT.PL.Lattice step by step; each step pads the new
-- coordinate map to the chain's depth (padTo).  A chain has depth d, so
-- a hat has depth d + 1.
--
-- Size: (N + 1)ᵈ hats, each with two chains; balanced trees of maxᵈ
-- would give depth ⌈log₂ (d + 1)⌉ + 1 (UAT.md, phase 3).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.ReLU.Box
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality.Core as ≡

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F using (bound-ℕ; fromℕ-*)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; x≤∣x∣; ∣∣≤-resp-≈; 0≤*0≤)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open IsPseudoOrderedLattice L using (⊔-cong; ⊓-cong; x⊓y≤y)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; abs; Σ-cong; 0≤Σ-abs; Σ-abs-mono)

open import UAT.Base F L using (Point; _∈ᴮ[_,_]; Close; Within; IsUniformlyContinuousᴮ)
open import UAT.Family using (_∷ᶠ_)
open import UAT.Net.Shallow F L using (relu)
open import UAT.Net.Deep F L
open import UAT.PL.Lattice F L using (Vertex; Σᵛ; Σᵛ-cong; Grid; lo; hi; cut; module Hats)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- lo and hi as chains of maxᵈ and minᵈ
--
-- P i k is a depth-0 network for the grid point T i k; the chain starts
-- from an accumulator network N (for a) and folds in one coordinate at
-- a time, as lo and hi do.

loᵈ : ∀ {m D} n → (ℕ → ℕ → Deep m 0 1) → Vertex → Deep m D 1 → Deep m (D +ᵗ n) 1
loᵈ         zero    P v N = N
loᵈ {D = D} (suc n) P v N =
  loᵈ n (λ i → P (suc i)) (λ i → v (suc i)) (maxᵈ N (padTo D (P 0 (v 0))))

hiᵈ : ∀ {m D} n → (ℕ → ℕ → Deep m 0 1) → Vertex → Deep m D 1 → Deep m (D +ᵗ n) 1
hiᵈ         zero    P v N = N
hiᵈ {D = D} (suc n) P v N =
  hiᵈ n (λ i → P (suc i)) (λ i → v (suc i)) (minᵈ N (padTo D (P 0 (suc (v 0)))))

⟦loᵈ⟧ : ∀ {m D} n P v (N : Deep m D 1) (T : Grid) x {y} →
        (∀ i k → i ℕ.< n → ⟦ P i k ⟧ᵈ x 0 ≈ T i k) → ⟦ N ⟧ᵈ x 0 ≈ y →
        ⟦ loᵈ n P v N ⟧ᵈ x 0 ≈ lo n T v y
⟦loᵈ⟧         zero    P v N T x hP hN = hN
⟦loᵈ⟧ {D = D} (suc n) P v N T x hP hN =
  ⟦loᵈ⟧ n (λ i → P (suc i)) (λ i → v (suc i)) _ (λ i → T (suc i)) x
    (λ i k i<n → hP (suc i) k (s≤s i<n))
    (trans (⟦maxᵈ⟧ N (padTo D (P 0 (v 0))) x)
           (⊔-cong hN (trans (⟦padTo⟧ D (P 0 (v 0)) x) (hP 0 (v 0) (s≤s z≤n)))))

⟦hiᵈ⟧ : ∀ {m D} n P v (N : Deep m D 1) (T : Grid) x {y} →
        (∀ i k → i ℕ.< n → ⟦ P i k ⟧ᵈ x 0 ≈ T i k) → ⟦ N ⟧ᵈ x 0 ≈ y →
        ⟦ hiᵈ n P v N ⟧ᵈ x 0 ≈ hi n T v y
⟦hiᵈ⟧         zero    P v N T x hP hN = hN
⟦hiᵈ⟧ {D = D} (suc n) P v N T x hP hN =
  ⟦hiᵈ⟧ n (λ i → P (suc i)) (λ i → v (suc i)) _ (λ i → T (suc i)) x
    (λ i k i<n → hP (suc i) k (s≤s i<n))
    (trans (⟦minᵈ⟧ N (padTo D (P 0 (suc (v 0)))) x)
           (⊓-cong hN (trans (⟦padTo⟧ D (P 0 (suc (v 0))) x) (hP 0 (suc (v 0)) (s≤s z≤n)))))

------------------------------------------------------------------------
-- Sums over vertices

Σᵛᵈ : ∀ {m D} → ℕ → ℕ → (Vertex → Deep m D 1) → Deep m D 1
Σᵛᵈ zero    K g = g (λ _ → 0)
Σᵛᵈ (suc e) K g = Σᵈ K (λ k → Σᵛᵈ e K (λ v → g (k ∷ᶠ v)))

⟦Σᵛᵈ⟧ : ∀ {m D} e K (g : Vertex → Deep m D 1) x →
        ⟦ Σᵛᵈ e K g ⟧ᵈ x 0 ≈ Σᵛ e K (λ v → ⟦ g v ⟧ᵈ x 0)
⟦Σᵛᵈ⟧ zero    K g x = refl
⟦Σᵛᵈ⟧ (suc e) K g x =
  trans (⟦Σᵈ⟧ K _ x) (Σ-cong K (λ k → ⟦Σᵛᵈ⟧ e K (λ v → g (k ∷ᶠ v)) x))

------------------------------------------------------------------------
-- The last hidden layer of a hat: (y₀, y₁) ↦ w · relu (y₀ − y₁)

private
  Wdiff : ℕ → ℕ → A
  Wdiff _ 0 = 1#
  Wdiff _ 1 = - 1#
  Wdiff _ _ = 0#

Bdiff : Affine 2 1
Bdiff = record { W = Wdiff ; b = λ _ → 0# }

Cscale : A → Affine 1 1
Cscale w = record { W = λ _ _ → w ; b = λ _ → 0# }

diff-layer : ∀ w y → aff (Cscale w) (λ i → relu (aff Bdiff y i)) 0 ≈ (w * relu (y 0 - y 1))
diff-layer w y =
  trans (solve 2 (λ w z → (con (+ 0) :+ w :* z) :+ con (+ 0) := w :* z) refl w _)
        (*-cong refl (relu-cong
          (solve 2 (λ y₀ y₁ → ((con (+ 0) :+ con (+ 1) :* y₀) :+ (:- con (+ 1)) :* y₁) :+ con (+ 0)
                              := y₀ :- y₁) refl (y 0) (y 1))))

------------------------------------------------------------------------
-- The interpolant as a network

module Net (d : ℕ) (l u : Point) (M N : ℕ) (val : Vertex → A) where

  open Hats d l u M N

  piece : ℕ → ℕ → Deep d 0 1
  piece i k = coordᵈ i (t i k)

  ⟦piece⟧ : ∀ x i k → i ℕ.< d → ⟦ piece i k ⟧ᵈ x 0 ≈ T x i k
  ⟦piece⟧ x i k i<d = ⟦coordᵈ⟧ i (t i k) x i<d

  loN hiN : Vertex → Deep d (0 +ᵗ d) 1
  loN v = loᵈ d piece v (constᵈ 0#)
  hiN v = hiᵈ d piece v (constᵈ h)

  -- hat v x · val v, at depth d + 1
  termᵈ : Vertex → Deep d (suc (0 +ᵗ d)) 1
  termᵈ v = snoc (hiN v ∥ loN v) Bdiff (Cscale (s * val v))

  ⟦termᵈ⟧ : ∀ v x → ⟦ termᵈ v ⟧ᵈ x 0 ≈ (hat v x * val v)
  ⟦termᵈ⟧ v x =
    trans (⟦snoc⟧ (hiN v ∥ loN v) Bdiff (Cscale (s * val v)) x 0)
    (trans (diff-layer (s * val v) (⟦ hiN v ∥ loN v ⟧ᵈ x))
    (trans (*-cong refl (relu-cong (+-cong (trans (⟦∥⟧ (hiN v) (loN v) x 0) hi≈)
                                           (-‿cong (trans (⟦∥⟧ (hiN v) (loN v) x 1) lo≈)))))
           (solve 3 (λ s w c → (s :* w) :* c := (s :* c) :* w) refl s (val v) (cut d (T x) v 0# h))))
    where
    hP : ∀ i k → i ℕ.< d → ⟦ piece i k ⟧ᵈ x 0 ≈ T x i k
    hP = ⟦piece⟧ x

    hi≈ : ⟦ hiN v ⟧ᵈ x 0 ≈ hi d (T x) v h
    hi≈ = ⟦hiᵈ⟧ d piece v (constᵈ h) (T x) x hP (⟦constᵈ⟧ {d} h x)

    lo≈ : ⟦ loN v ⟧ᵈ x 0 ≈ lo d (T x) v 0#
    lo≈ = ⟦loᵈ⟧ d piece v (constᵈ 0#) (T x) x hP (⟦constᵈ⟧ {d} 0# x)

  net : Deep d (suc d) 1
  net = castᵈ (≡.cong suc (+ᵗ-≡ 0 d)) (Σᵛᵈ d K termᵈ)

  net≈interp : ∀ x → ⟦ net ⟧ᵈ x 0 ≈ interp val x
  net≈interp x =
    trans (⟦castᵈ⟧ (≡.cong suc (+ᵗ-≡ 0 d)) (Σᵛᵈ d K termᵈ) x 0)
    (trans (⟦Σᵛᵈ⟧ d K termᵈ x) (Σᵛ-cong d K (λ v → ⟦termᵈ⟧ v x)))

------------------------------------------------------------------------
-- The theorem

relu-uat-box : IsArchimedean → ∀ d l u → DeepReLU-UAT d (suc d) l u
relu-uat-box arch d l u f uc n = net , within
  where
  open IsUniformlyContinuousᴮ uc

  M : ℕ
  M = ω n

  -- A bound on every side of the box.
  g : ℕ → A
  g i = u i - l i

  R : A
  R = Σ[< d ] abs g

  K₀ : ℕ
  K₀ = proj₁ (bound-ℕ arch R)

  N : ℕ
  N = K₀ ℕ.* suc M

  open Hats d l u M N

  val : Vertex → A
  val v = f (pt v)

  open Net d l u M N val using (net; net≈interp)

  side≤R : ∀ i → i ℕ.< d → g i ≤ R
  side≤R i i<d =
    ≤-trans (x≤∣x∣ (g i))
    (≤-trans (≤-respˡ-≈ (+-identityˡ ∣ g i ∣) (+-mono-≤ ∣ g i ∣ (0≤Σ-abs g i)))
             (Σ-abs-mono g i<d))

  -- The grid reaches past u.
  u≤tN : ∀ i → i ℕ.< d → u i ≤ t i N
  u≤tN i i<d =
    ≤-respʳ-≈ (sym tN≈)
      (≤-respˡ-≈ (solve 2 (λ l u → l :+ (u :- l) := u) refl (l i) (u i))
        (+-mono-≤ˡ (l i) (≤-trans (side≤R i i<d) (proj₂ (bound-ℕ arch R)))))
    where
    tN≈ : t i N ≈ (l i + fromℕ K₀)
    tN≈ = +-cong refl
            (trans (*-cong (fromℕ-* K₀ (suc M)) refl)
            (trans (*-assoc (fromℕ K₀) s h)
            (trans (*-cong refl s*h) (*-identityʳ (fromℕ K₀)))))

  within : Within d n l u f (λ x → ⟦ net ⟧ᵈ x 0)
  within x x∈ =
    ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (net≈interp x)))) (bound val x∈ u≤tN near)
    where
    pt∈ : ∀ v → _∈ᴮ[_,_] {d} (pt v) l u
    pt∈ v i i<d = mk∈ (⊓-glb l≤t (≤-trans (_∈[_,_].lo xi∈) (_∈[_,_].hi xi∈)))
                      (x⊓y≤y (t i (v i)) (u i))
      where
      xi∈ = x∈ i i<d
      l≤t : l i ≤ t i (v i)
      l≤t = ≤-respˡ-≈ (+-identityʳ (l i)) (+-mono-≤ˡ (l i) (0≤*0≤ (0≤fromℕ (v i)) 0≤h))

    near : ∀ v → Close d h x (pt v) → ∣ f x - val v ∣ ≤ 1/[1+ n ]
    near v close = est n x (pt v) x∈ (pt∈ v) close
