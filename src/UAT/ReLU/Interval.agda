{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The universal approximation theorem for ReLU networks in one
-- dimension (UAT.md, phase 1):
--
--   relu-uat : IsArchimedean → ∀ l u → ReLU-UAT 1 l u
--
-- Every uniformly continuous f on [ l , u ] is approximated to
-- 1/[1+ n ] by a one-hidden-layer ReLU network.  Construction, with ω
-- the modulus of f:
--
--   step   h = 1/[1+ ω n ], so points within h of each other have
--          values within 1/[1+ n ]
--   grid   N = 1 + K·(1 + ω n) segments, with u − l ≤ K (Archimedean),
--          so the grid t k = l + k·h reaches past u
--   values v k = f at the clamped grid point t k ⊓ u (inside the box)
--   net    the interpolant of UAT.PL.Interval, written out as 2N
--          hidden units: D k · relu (x − t k) for k < N, then
--          −D k · relu (x − t (k+1)) (net≈interp)
--
-- Width 2N = 2 + 2K·(1 + ω n): linear in the modulus.  No hypothesis
-- l < u is needed (an empty box is approximated by anything).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.ReLU.Interval
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality.Core as ≡

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F using (bound-ℕ; fromℕ-*; fromℕ≤suc)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open IsPseudoOrderedLattice L using (x⊓y≤y)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-split; Σ-+)

open import UAT.Base F L
open import UAT.Net.Shallow F L
open import UAT.PL.Interval F L using (module Grid)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Two families side by side: pick n p q j is p j for j < n and
-- q (j − n) above.

pick : ℕ → (ℕ → A) → (ℕ → A) → ℕ → A
pick zero    p q j       = q j
pick (suc n) p q zero    = p 0
pick (suc n) p q (suc j) = pick n (λ i → p (suc i)) q j

pick-< : ∀ n p q j → j ℕ.< n → pick n p q j ≡.≡ p j
pick-< (suc n) p q zero    _         = ≡.refl
pick-< (suc n) p q (suc j) (s≤s j<n) = pick-< n (λ i → p (suc i)) q j j<n

pick-+ : ∀ n p q i → pick n p q (n ℕ.+ i) ≡.≡ q i
pick-+ zero    p q i = ≡.refl
pick-+ (suc n) p q i = pick-+ n (λ i → p (suc i)) q i

≡⇒≈ : ∀ {x y} → x ≡.≡ y → x ≈ y
≡⇒≈ ≡.refl = refl

relu-cong : ∀ {y z} → y ≈ z → relu y ≈ relu z
relu-cong y≈z = IsPseudoOrderedLattice.⊔-cong L y≈z refl

------------------------------------------------------------------------
-- The network of an interpolant

module Net (l u : A) (M N′ : ℕ) (v : ℕ → A) where

  open Grid l u M N′ v

  net : Shallow
  net = record
    { h  = N ℕ.+ N
    ; w  = λ _ _ → 1#
    ; b  = pick N (λ k → - t k) (λ k → - t (suc k))
    ; c  = pick N D (λ k → - D k)
    ; c₀ = v 0
    }

  net≈interp : ∀ x → ⟦ net ⟧ˢ 1 relu x ≈ interp (x 0)
  net≈interp x =
    +-cong refl
      (trans (Σ-split unit N N)
      (trans (+-cong (Σ-cong< N lower) (Σ-cong N upper))
             (sym (trans (Σ-cong N (λ k → split k)) (Σ-+ _ _ N)))))
    where
    y = x 0

    in₁ : (0# + (1# * y)) ≈ y
    in₁ = solve 1 (λ y → con (+ 0) :+ con (+ 1) :* y := y) refl y

    unit : ℕ → A
    unit j = Shallow.c net j * relu ((Σ[< 1 ] λ i → Shallow.w net j i * x i) + Shallow.b net j)

    lower : ∀ k → k ℕ.< N → unit k ≈ (D k * relu (y - t k))
    lower k k<N =
      *-cong (≡⇒≈ (pick-< N D (λ k → - D k) k k<N))
             (relu-cong (+-cong in₁ (≡⇒≈ (pick-< N (λ k → - t k) (λ k → - t (suc k)) k k<N))))

    upper : ∀ k → unit (N ℕ.+ k) ≈ ((- D k) * relu (y - t (suc k)))
    upper k =
      *-cong (≡⇒≈ (pick-+ N D (λ k → - D k) k))
             (relu-cong (+-cong in₁ (≡⇒≈ (pick-+ N (λ k → - t k) (λ k → - t (suc k)) k))))

    split : ∀ k → (D k * ramp k y) ≈ ((D k * relu (y - t k)) + ((- D k) * relu (y - t (suc k))))
    split k = solve 3 (λ d p q → d :* (p :- q) := d :* p :+ (:- d) :* q)
                      refl (D k) (relu (y - t k)) (relu (y - t (suc k)))

------------------------------------------------------------------------
-- The theorem

relu-uat : IsArchimedean → ∀ l u → ReLU-UAT 1 l u
relu-uat arch l u f uc n = net , within
  where
  open IsUniformlyContinuousᴮ uc

  l₀ u₀ : A
  l₀ = l 0
  u₀ = u 0

  M : ℕ
  M = ω n

  K : ℕ
  K = proj₁ (bound-ℕ arch (u₀ - l₀))

  -- Clamped grid points, as constant points of the box.
  module G₀ = Grid l₀ u₀ M 0 (λ _ → 0#)

  pt : ℕ → Point
  pt k _ = G₀.t k ⊓ u₀

  v : ℕ → A
  v k = f (pt k)

  N′ : ℕ
  N′ = K ℕ.* suc M

  open Grid l₀ u₀ M N′ v
  open Net l₀ u₀ M N′ v using (net; net≈interp)

  -- The grid reaches past u.
  u≤tN : u₀ ≤ t N
  u≤tN = ≤-trans u≤tN′ (t-mono (ℕP.n≤1+n N′))
    where
    tN′≈ : t N′ ≈ (l₀ + fromℕ K)
    tN′≈ = +-cong refl
             (trans (*-cong (fromℕ-* K (suc M)) refl)
             (trans (*-assoc (fromℕ K) s h)
             (trans (*-cong refl s*h) (*-identityʳ (fromℕ K)))))
    u≤tN′ : u₀ ≤ t N′
    u≤tN′ = ≤-respʳ-≈ (sym tN′≈)
              (≤-respˡ-≈ (solve 2 (λ l u → l :+ (u :- l) := u) refl l₀ u₀)
                (+-mono-≤ˡ l₀ (proj₂ (bound-ℕ arch (u₀ - l₀)))))

  within : Within 1 n l u f (λ x → ⟦ net ⟧ˢ 1 relu x)
  within x x∈ =
    ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (net≈interp x))))
      (bound l≤y y≤u u≤tN near)
    where
    y = x 0

    a∈ : y ∈[ l₀ , u₀ ]
    a∈ = x∈ 0 (s≤s z≤n)

    l≤y : l₀ ≤ y
    l≤y = _∈[_,_].lo a∈

    y≤u : y ≤ u₀
    y≤u = _∈[_,_].hi a∈

    pt∈ : ∀ k → _∈ᴮ[_,_] {1} (pt k) l u
    pt∈ k zero    _ = mk∈ (⊓-glb (≤-trans (≤-respʳ-≈ (sym t-0) ≤-refl) (t-mono {0} {k} z≤n))
                                 (≤-trans l≤y y≤u))
                          (x⊓y≤y (t k) u₀)
    pt∈ k (suc i) (s≤s ())

    near : ∀ k → ∣ y - (t k ⊓ u₀) ∣ ≤ h → ∣ f x - v k ∣ ≤ 1/[1+ n ]
    near k close = est n x (pt k) x∈ (pt∈ k) close′
      where
      close′ : Close 1 h x (pt k)
      close′ zero    _       = close
      close′ (suc i) (s≤s ())
