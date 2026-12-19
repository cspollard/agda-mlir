{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The universal approximation theorem for deep ReLU networks on boxes
-- (UAT.md, phase 3, step 3):
--
--   relu-uat-box      : IsArchimedean → ∀ d l u → DeepReLU-UAT d (suc d) l u
--   relu-uat-box-tree : IsArchimedean → ∀ d k l u → d < 2 ^ k →
--                       DeepReLU-UAT d (suc k) l u
--   relu-uat-box-log  : IsArchimedean → ∀ d l u →
--                       DeepReLU-UAT d (suc ⌈log₂ (suc d) ⌉) l u
--
-- Every uniformly continuous f on Πᵢ<d [ l i , u i ] is approximated to
-- 1/[1+ n ] by a ReLU network with d + 1 hidden layers, and by one with
-- ⌈log₂ (d + 1)⌉ + 1 (phase 3, step 5).  Construction, with ω the
-- modulus of f:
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
-- Balanced trees of maxᵈ and minᵈ (maxTᵈ, minTᵈ) over the d + 1 values,
-- repeated to fill 2ᵏ leaves (repeats do not change a max), give depth
-- k + 1 whenever d < 2ᵏ.  A tree is shown equal to lo (hi) by
-- antisymmetry: both are the least upper (greatest lower) bound of the
-- same values, so no associativity is needed.  Both networks feed one
-- proof, box-theorem.
--
-- Size: (N + 1)ᵈ hats, each with two chains or two trees.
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
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s; _^_; _∸_; ⌈_/2⌉; ⌊_/2⌋)
import Data.Nat.Properties as ℕP
open import Data.Nat.Induction using (<-rec)
open import Data.Nat.Logarithm using (⌈log₂_⌉; ⌈log₂⌉-mono-≤; ⌈log₂⌈n/2⌉⌉≡⌈log₂n⌉∸1; ⌈log₂2^n⌉≡n)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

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
open import UAT.PL.Lattice F L
  using (Vertex; Σᵛ; Σᵛ-cong; Grid; lo; hi; cut; lo-x; lo-T; hi-y; hi-T; lo-lub; hi-glb; module Hats)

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

  -- hat v x · val v, one layer above networks for hi and lo
  hatᵈ : ∀ {D} → Vertex → Deep d D 1 → Deep d D 1 → Deep d (suc D) 1
  hatᵈ v H Lo = snoc (H ∥ Lo) Bdiff (Cscale (s * val v))

  ⟦hatᵈ⟧ : ∀ {D} v (H Lo : Deep d D 1) x →
           ⟦ H ⟧ᵈ x 0 ≈ hi d (T x) v h → ⟦ Lo ⟧ᵈ x 0 ≈ lo d (T x) v 0# →
           ⟦ hatᵈ v H Lo ⟧ᵈ x 0 ≈ (hat v x * val v)
  ⟦hatᵈ⟧ v H Lo x hi≈ lo≈ =
    trans (⟦snoc⟧ (H ∥ Lo) Bdiff (Cscale (s * val v)) x 0)
    (trans (diff-layer (s * val v) (⟦ H ∥ Lo ⟧ᵈ x))
    (trans (*-cong refl (relu-cong (+-cong (trans (⟦∥⟧ H Lo x 0) hi≈)
                                           (-‿cong (trans (⟦∥⟧ H Lo x 1) lo≈)))))
           (solve 3 (λ s w c → (s :* w) :* c := (s :* c) :* w) refl s (val v) (cut d (T x) v 0# h))))

  -- With chains, at depth d + 1
  termᵈ : Vertex → Deep d (suc (0 +ᵗ d)) 1
  termᵈ v = hatᵈ v (hiN v) (loN v)

  ⟦termᵈ⟧ : ∀ v x → ⟦ termᵈ v ⟧ᵈ x 0 ≈ (hat v x * val v)
  ⟦termᵈ⟧ v x = ⟦hatᵈ⟧ v (hiN v) (loN v) x
    (⟦hiᵈ⟧ d piece v (constᵈ h) (T x) x (⟦piece⟧ x) (⟦constᵈ⟧ {d} h x))
    (⟦loᵈ⟧ d piece v (constᵈ 0#) (T x) x (⟦piece⟧ x) (⟦constᵈ⟧ {d} 0# x))

  net : Deep d (suc d) 1
  net = castᵈ (≡.cong suc (+ᵗ-≡ 0 d)) (Σᵛᵈ d K termᵈ)

  net≈interp : ∀ x → ⟦ net ⟧ᵈ x 0 ≈ interp val x
  net≈interp x =
    trans (⟦castᵈ⟧ (≡.cong suc (+ᵗ-≡ 0 d)) (Σᵛᵈ d K termᵈ) x 0)
    (trans (⟦Σᵛᵈ⟧ d K termᵈ x) (Σᵛ-cong d K (λ v → ⟦termᵈ⟧ v x)))

  -- With balanced trees, at depth k + 1 for d < 2ᵏ.  Leaf j is the seed
  -- (j = 0) or grid map j − 1, with j clamped to d.
  module Tree (k : ℕ) (d<2ᵏ : d ℕ.< 2 ^ k) where

    leaves : Deep d 0 1 → (ℕ → Deep d 0 1) → ℕ → Deep d 0 1
    leaves c p j = (c ∷ᶠ p) (j ℕ.⊓ d)

    private
      0<2ᵏ : 0 ℕ.< 2 ^ k
      0<2ᵏ = ℕP.≤-trans (s≤s z≤n) d<2ᵏ

      at-suc : ∀ c p i → i ℕ.< d → leaves c p (suc i) ≡ p i
      at-suc c p i i<d = ≡.cong (c ∷ᶠ p) (ℕP.m≤n⇒m⊓n≡m {suc i} {d} i<d)

      suc<2ᵏ : ∀ i → i ℕ.< d → suc i ℕ.< 2 ^ k
      suc<2ᵏ i i<d = ℕP.≤-<-trans i<d d<2ᵏ

      ≡⇒≤ : ∀ {N N′ : Deep d 0 1} x → N ≡ N′ → ⟦ N ⟧ᵈ x 0 ≤ ⟦ N′ ⟧ᵈ x 0
      ≡⇒≤ x e = ≤-reflexive (≡⇒≈ (≡.cong (λ N → ⟦ N ⟧ᵈ x 0) e))

    loT : Vertex → Deep d k 1
    loT v = maxTᵈ k (leaves (constᵈ 0#) (λ i → piece i (v i)))

    hiT : Vertex → Deep d k 1
    hiT v = minTᵈ k (leaves (constᵈ h) (λ i → piece i (suc (v i))))

    ⟦loT⟧ : ∀ v x → ⟦ loT v ⟧ᵈ x 0 ≈ lo d (T x) v 0#
    ⟦loT⟧ v x = ≤-antisym′ (maxT-lub k P x (λ j _ → leaf≤ (j ℕ.⊓ d) (ℕP.m⊓n≤n j d)))
                           (lo-lub d (T x) v 0# seed≤ grid≤)
      where
      p : ℕ → Deep d 0 1
      p i = piece i (v i)
      P = leaves (constᵈ 0#) p

      leaf≤ : ∀ i → i ℕ.≤ d → ⟦ (constᵈ 0# ∷ᶠ p) i ⟧ᵈ x 0 ≤ lo d (T x) v 0#
      leaf≤ zero    _         = ≤-respˡ-≈ (sym (⟦constᵈ⟧ {d} 0# x)) (lo-x d (T x) v 0#)
      leaf≤ (suc i) i<d       = ≤-respˡ-≈ (sym (⟦piece⟧ x i (v i) i<d)) (lo-T d (T x) v 0# i i<d)

      seed≤ : 0# ≤ ⟦ loT v ⟧ᵈ x 0
      seed≤ = ≤-respˡ-≈ (⟦constᵈ⟧ {d} 0# x) (maxT-ub k P x 0 0<2ᵏ)

      grid≤ : ∀ i → i ℕ.< d → T x i (v i) ≤ ⟦ loT v ⟧ᵈ x 0
      grid≤ i i<d = ≤-respˡ-≈ (⟦piece⟧ x i (v i) i<d)
        (≤-trans (≡⇒≤ x (≡.sym (at-suc (constᵈ 0#) p i i<d))) (maxT-ub k P x (suc i) (suc<2ᵏ i i<d)))

    ⟦hiT⟧ : ∀ v x → ⟦ hiT v ⟧ᵈ x 0 ≈ hi d (T x) v h
    ⟦hiT⟧ v x = ≤-antisym′ (hi-glb d (T x) v h ≤seed ≤grid)
                           (minT-glb k P x (λ j _ → ≤leaf (j ℕ.⊓ d) (ℕP.m⊓n≤n j d)))
      where
      p : ℕ → Deep d 0 1
      p i = piece i (suc (v i))
      P = leaves (constᵈ h) p

      ≤leaf : ∀ i → i ℕ.≤ d → hi d (T x) v h ≤ ⟦ (constᵈ h ∷ᶠ p) i ⟧ᵈ x 0
      ≤leaf zero    _         = ≤-respʳ-≈ (sym (⟦constᵈ⟧ {d} h x)) (hi-y d (T x) v h)
      ≤leaf (suc i) i<d       = ≤-respʳ-≈ (sym (⟦piece⟧ x i (suc (v i)) i<d)) (hi-T d (T x) v h i i<d)

      ≤seed : ⟦ hiT v ⟧ᵈ x 0 ≤ h
      ≤seed = ≤-respʳ-≈ (⟦constᵈ⟧ {d} h x) (minT-lb k P x 0 0<2ᵏ)

      ≤grid : ∀ i → i ℕ.< d → ⟦ hiT v ⟧ᵈ x 0 ≤ T x i (suc (v i))
      ≤grid i i<d = ≤-respʳ-≈ (⟦piece⟧ x i (suc (v i)) i<d)
        (≤-trans (minT-lb k P x (suc i) (suc<2ᵏ i i<d)) (≡⇒≤ x (at-suc (constᵈ h) p i i<d)))

    netᵀ : Deep d (suc k) 1
    netᵀ = Σᵛᵈ d K (λ v → hatᵈ v (hiT v) (loT v))

    netᵀ≈interp : ∀ x → ⟦ netᵀ ⟧ᵈ x 0 ≈ interp val x
    netᵀ≈interp x =
      trans (⟦Σᵛᵈ⟧ d K (λ v → hatᵈ v (hiT v) (loT v)) x)
            (Σᵛ-cong d K (λ v → ⟦hatᵈ⟧ v (hiT v) (loT v) x (⟦hiT⟧ v x) (⟦loT⟧ v x)))

------------------------------------------------------------------------
-- The theorem

-- From any network for the interpolant, at any depth D.
box-theorem : IsArchimedean → ∀ d l u {D} (mk : ℕ → ℕ → (Vertex → A) → Deep d D 1) →
              (∀ M N val x → ⟦ mk M N val ⟧ᵈ x 0 ≈ Hats.interp d l u M N val x) →
              DeepReLU-UAT d D l u
box-theorem arch d l u mk mk≈ f uc n = net , within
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

  net = mk M N val

  net≈interp : ∀ x → ⟦ net ⟧ᵈ x 0 ≈ interp val x
  net≈interp = mk≈ M N val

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

relu-uat-box : IsArchimedean → ∀ d l u → DeepReLU-UAT d (suc d) l u
relu-uat-box arch d l u =
  box-theorem arch d l u (λ M N val → Net.net d l u M N val) (λ M N val → Net.net≈interp d l u M N val)

relu-uat-box-tree : IsArchimedean → ∀ d k l u → d ℕ.< 2 ^ k → DeepReLU-UAT d (suc k) l u
relu-uat-box-tree arch d k l u d<2ᵏ =
  box-theorem arch d l u (λ M N val → Net.Tree.netᵀ d l u M N val k d<2ᵏ)
                         (λ M N val → Net.Tree.netᵀ≈interp d l u M N val k d<2ᵏ)

------------------------------------------------------------------------
-- Depth ⌈log₂ (d + 1)⌉ + 1

private
  suc∸1 : ∀ L → 1 ℕ.≤ L → suc (L ∸ 1) ≡ L
  suc∸1 (suc L) _ = ≡.refl

  -- n ≤ 2 ^ ⌈log₂ n⌉, by halving: n ≤ 2·⌈n/2⌉ and ⌈log₂ ⌈n/2⌉⌉ = ⌈log₂ n⌉ − 1.
  ≤2^⌈log₂⌉ : ∀ n → n ℕ.≤ 2 ^ ⌈log₂ n ⌉
  ≤2^⌈log₂⌉ = <-rec (λ n → n ℕ.≤ 2 ^ ⌈log₂ n ⌉) step
    where
    step : ∀ n → (∀ {m} → m ℕ.< n → m ℕ.≤ 2 ^ ⌈log₂ m ⌉) → n ℕ.≤ 2 ^ ⌈log₂ n ⌉
    step zero          rec = z≤n
    step (suc zero)    rec = s≤s z≤n
    step (suc (suc m)) rec =
      ℕP.≤-trans (ℕP.≤-reflexive (≡.sym (ℕP.⌊n/2⌋+⌈n/2⌉≡n n)))
      (ℕP.≤-trans (ℕP.+-monoˡ-≤ c (ℕP.⌊n/2⌋≤⌈n/2⌉ n))
      (ℕP.≤-trans (ℕP.+-mono-≤ c≤ (ℕP.≤-trans c≤ (ℕP.m≤m+n _ 0)))
                  (ℕP.≤-reflexive (≡.cong (2 ^_) (suc∸1 lg 1≤lg)))))
      where
      n = suc (suc m)
      c = ⌈ n /2⌉
      lg = ⌈log₂ n ⌉

      1≤lg : 1 ℕ.≤ lg
      1≤lg = ℕP.≤-trans (ℕP.≤-reflexive (≡.sym (⌈log₂2^n⌉≡n 1))) (⌈log₂⌉-mono-≤ {2} {n} (s≤s (s≤s z≤n)))

      c≤ : c ℕ.≤ 2 ^ (lg ∸ 1)
      c≤ = ℕP.≤-trans (rec (ℕP.⌈n/2⌉<n m))
                      (ℕP.≤-reflexive (≡.cong (2 ^_) (⌈log₂⌈n/2⌉⌉≡⌈log₂n⌉∸1 n)))

relu-uat-box-log : IsArchimedean → ∀ d l u → DeepReLU-UAT d (suc ⌈log₂ (suc d) ⌉) l u
relu-uat-box-log arch d l u = relu-uat-box-tree arch d ⌈log₂ (suc d) ⌉ l u (≤2^⌈log₂⌉ (suc d))
