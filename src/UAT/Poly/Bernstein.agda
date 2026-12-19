{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bernstein polynomials (UAT.md, phase 4, step 1), with the rate given
-- by the modulus.
--
--   b n k y        the Bernstein basis, by de Casteljau's recursion
--                    b (n+1) k = (1 − y)·b n k + y·b n (k − 1)
--                  so no binomial coefficients appear
--   S n g y        Σₖ≤ₙ g k · b n k y, and S-step, the recursion every
--                  moment follows from
--   moments        S n 1 = 1, S n k = n·y, S n k² = (n² − n)·y² + n·y,
--                  and the variance S n (k·h − y)² = h·y·(1 − y) for
--                  n·h = 1
--
-- On the box [0, 1]ᵈ, the basis is the product Bᵈ d n x v = Πᵢ b n vᵢ xᵢ,
-- summed over the vertices by UAT.PL.Lattice's Σᵛ:
--
--   ΣB             Σᵥ Bᵈ v = 1
--   ΣBD            Σᵥ Bᵈ v · Dist x (v·h) = Var x = Σᵢ h·xᵢ(1 − xᵢ) ≤ d·h
--   term-bound     ∣ f x − f y ∣ ≤ ε + 2M·W²·Dist x y, for ε from closeness
--                  at δ, W·δ = 1, and ∣ f ∣ ≤ M: a ¬¬ split on whether x
--                  and y are δ-close (then ε) or some coordinate is
--                  far (then W²·Dist ≥ 1), so no sum is split
--   bern-bound     ∣ f x − Bern f x ∣ ≤ ε + 2M·W²·d·h, the sum of term-bound
--                  against the basis
--   bounded        a uniformly continuous f on [0, 1]ᵈ is bounded (a chain
--                  from 0 to z in 1 + ω 0 steps); the bound depends on ω
--                  and f 0 only, the proof on the estimate Est d f ω
--   bernstein′     the degree m + 1 from ω (n ⊗ 1), the bound and d; the
--                  error bound given Est d f ω
--   bernstein      every uniformly continuous f on [0, 1]ᵈ is within
--                  1/[1+ n ] of Bern of degree m + 1
--
-- On a general box Πᵢ [lᵢ, uᵢ], with K = K′ + 1 ≥ uᵢ − lᵢ (spread):
--
--   stretch        y ↦ (l + K·y) ⊓ u, from [0, 1]ᵈ into the box (given l ≤ u)
--   shrink         x ↦ (x − l)/K, from the box into [0, 1]ᵈ
--   Bernᴮ          Bern of f ∘ stretch at shrink x, a polynomial in x
--   bernstein-box  every uniformly continuous f on the box is within
--                  1/[1+ n ] of Bernᴮ.  No l ≤ u is assumed: each x of the
--                  box gives it, and the degree does not depend on it
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Poly.Bernstein
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
open import Data.Product.Base using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Negation using (DoubleNegation)
open import Relation.Binary.Bundles using (Setoid)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; *-mono-≤-nonneg; square-nonneg; 0≤+0≤; -‿anti-≤)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣+∣≤; ∣*∣≤; ∣∣≤-nonneg; 0≤∣x∣; 0≤bound; ∣-∣≤; ∣x*y∣≈∣x∣*∣y∣; 0≤*0≤; ∣∣≤-resp-≈; ≤⇒0≤-)
open import Upstream.Field.Properties F using (x[1-x]≤1)
open import Upstream.Field.Abs F L using (0≤⇒∣x∣≈x; ≈0⇒∣∣≤; [y-x]²≈∣x-y∣²; ∣x⊓u-y⊓u∣≤)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Upstream.Order.Properties isPseudoOrder using (≤⊎>-¬¬; ¬¬-≤)
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; x⊓y≤y; ⊓-cong)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb)
open import Upstream.Lattice.Properties L using (x≤y⇒x⊓y≈x)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open import UAT.Base F L using (Point; _∈ᴮ[_,_]; Close; Within; IsUniformlyContinuousᴮ)
open import UAT.Family using (_∷ᶠ_)
open import UAT.PL.Lattice F L
  using (Vertex; Σᵛ; Σᵛ-cong; Σᵛ-*ˡ; Σᵛ--; Σᵛ-+; Σᵛ-mono<; Σᵛ-∣∣≤)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; fromℕ-*; bound-ℕ; 0≤1/[1+]; 1/[1+]≤1; 1/[1+]-⊗; 1/[1+]-half)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-split; Σ-+; Σ-*ˡ; Σ-nonneg; Σ-mono<; Σ-∣∣≤; Σ-telescope)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  Sd : Setoid a ℓ
  Sd = record { isEquivalence = isEquivalence }

open import Data.Real.Abstract.Solver.Ring CR
open SetoidReasoning Sd

------------------------------------------------------------------------
-- The basis

b : ℕ → ℕ → A → A
b zero    zero    y = 1#
b zero    (suc k) y = 0#
b (suc n) zero    y = (1# - y) * b n 0 y
b (suc n) (suc k) y = ((1# - y) * b n (suc k) y) + (y * b n k y)

b-above : ∀ n k y → n ℕ.< k → b n k y ≈ 0#
b-above zero    (suc k) y _         = refl
b-above (suc n) (suc k) y (s≤s n<k) =
  trans (+-cong (*-cong refl (b-above n (suc k) y (ℕP.m<n⇒m<1+n n<k)))
                (*-cong refl (b-above n k y n<k)))
        (solve 2 (λ c y → (c :* con (+ 0)) :+ (y :* con (+ 0)) := con (+ 0)) refl (1# - y) y)

b-nonneg : ∀ n k {y} → 0# ≤ y → y ≤ 1# → 0# ≤ b n k y
b-nonneg zero    zero    0≤y y≤1 = <⇒≤ 0<1
b-nonneg zero    (suc k) 0≤y y≤1 = ≤-refl
b-nonneg (suc n) zero    0≤y y≤1 = 0≤*0≤ (≤⇒0≤- y≤1) (b-nonneg n 0 0≤y y≤1)
b-nonneg (suc n) (suc k) 0≤y y≤1 =
  0≤+0≤ (0≤*0≤ (≤⇒0≤- y≤1) (b-nonneg n (suc k) 0≤y y≤1)) (0≤*0≤ 0≤y (b-nonneg n k 0≤y y≤1))

------------------------------------------------------------------------
-- Sums against the basis

S : ℕ → (ℕ → A) → A → A
S n g y = Σ[< suc n ] (λ k → g k * b n k y)

S-cong : ∀ n {g g′} y → (∀ k → g k ≈ g′ k) → S n g y ≈ S n g′ y
S-cong n y eq = Σ-cong (suc n) (λ k → *-cong (eq k) refl)

S-+ : ∀ n g g′ y → S n (λ k → g k + g′ k) y ≈ (S n g y + S n g′ y)
S-+ n g g′ y = trans (Σ-cong (suc n) (λ k → distribʳ (b n k y) (g k) (g′ k))) (Σ-+ _ _ (suc n))

S-*ˡ : ∀ n c g y → S n (λ k → c * g k) y ≈ (c * S n g y)
S-*ˡ n c g y = trans (Σ-cong (suc n) (λ k → *-assoc c (g k) (b n k y))) (Σ-*ˡ c _ (suc n))

S-step : ∀ n g y → S (suc n) g y ≈ (((1# - y) * S n g y) + (y * S n (λ k → g (suc k)) y))
S-step n g y = begin
  Σ[< suc (suc n) ] f
    ≈⟨ Σ-split f 1 (suc n) ⟩
  ((0# + f 0) + (Σ[< suc n ] (λ i → f (suc i))))
    ≈⟨ +-cong refl (trans (Σ-cong (suc n) e) (Σ-+ _ _ (suc n))) ⟩
  ((0# + f 0) + ((Σ[< suc n ] (λ i → c * (g (suc i) * b n (suc i) y)))
                + (Σ[< suc n ] (λ i → y * (g (suc i) * b n i y)))))
    ≈⟨ +-cong refl (+-cong (Σ-*ˡ c _ (suc n)) (Σ-*ˡ y _ (suc n))) ⟩
  ((0# + f 0) + ((c * P) + (y * S n g′ y)))
    ≈⟨ solve 6 (λ g0 b0 c P y S′ → (con (+ 0) :+ g0 :* (c :* b0)) :+ ((c :* P) :+ (y :* S′))
                                  := (c :* ((g0 :* b0) :+ P)) :+ (y :* S′))
             refl (g 0) (b n 0 y) c P y (S n g′ y) ⟩
  ((c * ((g 0 * b n 0 y) + P)) + (y * S n g′ y))
    ≈⟨ +-cong (*-cong refl first) refl ⟩
  ((c * S n g y) + (y * S n g′ y)) ∎
  where
  c = 1# - y
  g′ = λ k → g (suc k)
  f = λ k → g k * b (suc n) k y
  h = λ k → g k * b n k y
  P = Σ[< suc n ] (λ i → g (suc i) * b n (suc i) y)

  e : ∀ i → f (suc i) ≈ ((c * (g (suc i) * b n (suc i) y)) + (y * (g (suc i) * b n i y)))
  e i = solve 5 (λ g c b₁ y b₀ → g :* ((c :* b₁) :+ (y :* b₀)) := (c :* (g :* b₁)) :+ (y :* (g :* b₀)))
              refl (g (suc i)) c (b n (suc i) y) y (b n i y)

  first : ((g 0 * b n 0 y) + P) ≈ S n g y
  first = begin
    ((g 0 * b n 0 y) + P)                  ≈⟨ +-cong (sym (+-identityˡ _)) refl ⟩
    ((0# + h 0) + P)                       ≈⟨ sym (Σ-split h 1 (suc n)) ⟩
    Σ[< suc (suc n) ] h                    ≈⟨ +-cong refl (*-cong refl (b-above n (suc n) y (ℕP.n<1+n n))) ⟩
    (S n g y + (g (suc n) * 0#))           ≈⟨ trans (+-cong refl (zeroʳ _)) (+-identityʳ _) ⟩
    S n g y ∎

------------------------------------------------------------------------
-- Moments

S-1 : ∀ n y → S n (λ _ → 1#) y ≈ 1#
S-1 zero    y = solve 0 (con (+ 0) :+ (con (+ 1) :* con (+ 1)) := con (+ 1)) refl
S-1 (suc n) y =
  trans (S-step n _ y)
  (trans (+-cong (*-cong refl (S-1 n y)) (*-cong refl (S-1 n y)))
         (solve 1 (λ y → ((con (+ 1) :- y) :* con (+ 1)) :+ (y :* con (+ 1)) := con (+ 1)) refl y))

S-k : ∀ n y → S n fromℕ y ≈ (fromℕ n * y)
S-k zero    y = solve 1 (λ y → con (+ 0) :+ (con (+ 0) :* con (+ 1)) := con (+ 0) :* y) refl y
S-k (suc n) y =
  trans (S-step n fromℕ y)
  (trans (+-cong (*-cong refl (S-k n y))
                 (*-cong refl (trans (S-+ n (λ _ → 1#) fromℕ y) (+-cong (S-1 n y) (S-k n y)))))
         (solve 2 (λ N y → ((con (+ 1) :- y) :* (N :* y)) :+ (y :* (con (+ 1) :+ (N :* y)))
                         := (con (+ 1) :+ N) :* y) refl (fromℕ n) y))

sq : ℕ → A
sq k = fromℕ k * fromℕ k

S-k² : ∀ n y → S n sq y ≈ ((((fromℕ n * fromℕ n) - fromℕ n) * (y * y)) + (fromℕ n * y))
S-k² zero    y =
  solve 1 (λ y → con (+ 0) :+ ((con (+ 0) :* con (+ 0)) :* con (+ 1))
               := (((con (+ 0) :* con (+ 0)) :- con (+ 0)) :* (y :* y)) :+ (con (+ 0) :* y)) refl y
S-k² (suc n) y =
  trans (S-step n sq y)
  (trans (+-cong (*-cong refl (S-k² n y)) (*-cong refl shifted))
         (solve 2 (λ N y → ((con (+ 1) :- y) :* ((((N :* N) :- N) :* (y :* y)) :+ (N :* y)))
                           :+ (y :* ((((((N :* N) :- N) :* (y :* y)) :+ (N :* y))
                                     :+ ((con (+ 2)) :* (N :* y))) :+ con (+ 1)))
                         := ((((con (+ 1) :+ N) :* (con (+ 1) :+ N)) :- (con (+ 1) :+ N)) :* (y :* y))
                            :+ ((con (+ 1) :+ N) :* y))
                  refl (fromℕ n) y))
  where
  N = fromℕ n
  shifted : S n (λ k → sq (suc k)) y ≈ ((((((N * N) - N) * (y * y)) + (N * y)) + ((1# + 1#) * (N * y))) + 1#)
  shifted = begin
    S n (λ k → sq (suc k)) y
      ≈⟨ S-cong n y (λ k → solve 1 (λ K → (con (+ 1) :+ K) :* (con (+ 1) :+ K)
                                        := ((K :* K) :+ ((con (+ 1) :+ con (+ 1)) :* K)) :+ con (+ 1))
                                  refl (fromℕ k)) ⟩
    S n (λ k → ((sq k + ((1# + 1#) * fromℕ k)) + 1#)) y
      ≈⟨ trans (S-+ n _ _ y) (+-cong (S-+ n _ _ y) (S-1 n y)) ⟩
    ((S n sq y + S n (λ k → (1# + 1#) * fromℕ k) y) + 1#)
      ≈⟨ +-cong (+-cong (S-k² n y) (trans (S-*ˡ n (1# + 1#) fromℕ y) (*-cong refl (S-k n y)))) refl ⟩
    ((((((N * N) - N) * (y * y)) + (N * y)) + ((1# + 1#) * (N * y))) + 1#) ∎

-- The variance at step h, for n·h = 1.
dev : A → A → ℕ → A
dev h y k = ((fromℕ k * h) - y) * ((fromℕ k * h) - y)

S-dev : ∀ n {h} y → (fromℕ n * h) ≈ 1# → S n (dev h y) y ≈ (h * (y * (1# - y)))
S-dev n {h} y nh≈1 = begin
  S n (dev h y) y
    ≈⟨ S-cong n y (λ k → solve 3 (λ K h y → ((K :* h) :- y) :* ((K :* h) :- y)
                                           := (((h :* h) :* (K :* K)) :+ ((:- ((con (+ 2) :* h) :* y)) :* K))
                                              :+ ((y :* y) :* con (+ 1)))
                                     refl (fromℕ k) h y) ⟩
  S n (λ k → ((((h * h) * sq k) + ((- (((1# + 1#) * h) * y)) * fromℕ k)) + ((y * y) * 1#))) y
    ≈⟨ trans (S-+ n _ _ y) (+-cong (S-+ n _ _ y) refl) ⟩
  ((S n (λ k → (h * h) * sq k) y + S n (λ k → (- (((1# + 1#) * h) * y)) * fromℕ k) y)
    + S n (λ _ → (y * y) * 1#) y)
    ≈⟨ +-cong (+-cong (trans (S-*ˡ n _ sq y) (*-cong refl (S-k² n y)))
                      (trans (S-*ˡ n _ fromℕ y) (*-cong refl (S-k n y))))
              (trans (S-*ˡ n _ (λ _ → 1#) y) (*-cong refl (S-1 n y))) ⟩
  ((((h * h) * ((((N * N) - N) * (y * y)) + (N * y))) + ((- (((1# + 1#) * h) * y)) * (N * y)))
    + ((y * y) * 1#))
    ≈⟨ solve 3 (λ N h y → ((h :* h) :* ((((N :* N) :- N) :* (y :* y)) :+ (N :* y))
                           :+ (:- ((con (+ 2) :* h) :* y)) :* (N :* y)) :+ ((y :* y) :* con (+ 1))
                         := G (N :* h) h y)
             refl N h y ⟩
  ⟦G⟧ (N * h)
    ≈⟨ G-cong nh≈1 ⟩
  ⟦G⟧ 1#
    ≈⟨ solve 2 (λ h y → ((((con (+ 1) :* con (+ 1)) :* (y :* y)) :- ((h :* con (+ 1)) :* (y :* y)))
                         :+ ((h :* con (+ 1)) :* y)) :- ((con (+ 2) :* con (+ 1)) :* (y :* y))
                         :+ (y :* y)
                       := h :* (y :* (con (+ 1) :- y))) refl h y ⟩
  h * (y * (1# - y)) ∎
  where
  N = fromℕ n
  -- The left side as a polynomial in u = N·h (and h, y).
  G : ∀ {m} → Polynomial m → Polynomial m → Polynomial m → Polynomial m
  G u h y = (((((u :* u) :* (y :* y)) :- ((h :* u) :* (y :* y))) :+ ((h :* u) :* y))
            :- ((con (+ 2) :* u) :* (y :* y))) :+ (y :* y)
  ⟦G⟧ : A → A
  ⟦G⟧ u = (((((u * u) * (y * y)) - ((h * u) * (y * y))) + ((h * u) * y))
          - (((1# + 1#) * u) * (y * y))) + (y * y)
  G-cong : ∀ {u u′} → u ≈ u′ → ⟦G⟧ u ≈ ⟦G⟧ u′
  G-cong e = +-cong (+-cong (+-cong (+-cong (*-cong (*-cong e e) refl) (-‿cong (*-cong (*-cong refl e) refl)))
                                    (*-cong (*-cong refl e) refl))
                            (-‿cong (*-cong (*-cong refl e) refl)))
                    refl

------------------------------------------------------------------------
-- The unit box

0ᵖ 1ᵖ : Point
0ᵖ _ = 0#
1ᵖ _ = 1#

Unit : ℕ → Point → Set ℓ₃
Unit d x = _∈ᴮ[_,_] {d} x 0ᵖ 1ᵖ

tail∈ : ∀ {d x} → Unit (suc d) x → Unit d (λ i → x (suc i))
tail∈ x∈ i i<d = x∈ (suc i) (s≤s i<d)

-- The estimate of IsUniformlyContinuousᴮ d 0ᵖ 1ᵖ f for a given modulus ω,
-- apart from ω: the degree depends on ω only, the bound on this.
Est : ℕ → (Point → A) → (ℕ → ℕ) → Set (a ⊔ˡ ℓ₃)
Est d f ω = ∀ n x y → Unit d x → Unit d y → Close d 1/[1+ ω n ] x y → ∣ f x - f y ∣ ≤ 1/[1+ n ]

private
  lo∈ : ∀ {d x} → Unit d x → ∀ i → i ℕ.< d → 0# ≤ x i
  lo∈ x∈ i i<d = _∈[_,_].lo (x∈ i i<d)

  hi∈ : ∀ {d x} → Unit d x → ∀ i → i ℕ.< d → x i ≤ 1#
  hi∈ x∈ i i<d = _∈[_,_].hi (x∈ i i<d)

------------------------------------------------------------------------
-- The basis on the box

Bᵈ : ℕ → ℕ → Point → Vertex → A
Bᵈ zero    n x v = 1#
Bᵈ (suc d) n x v = b n (v 0) (x 0) * Bᵈ d n (λ i → x (suc i)) (λ i → v (suc i))

Bᵈ-nonneg : ∀ d n {x} → Unit d x → ∀ v → 0# ≤ Bᵈ d n x v
Bᵈ-nonneg zero    n x∈ v = <⇒≤ 0<1
Bᵈ-nonneg (suc d) n x∈ v =
  0≤*0≤ (b-nonneg n (v 0) (lo∈ x∈ 0 (s≤s z≤n)) (hi∈ x∈ 0 (s≤s z≤n)))
        (Bᵈ-nonneg d n (tail∈ x∈) (λ i → v (suc i)))

ΣB : ∀ d n x → Σᵛ d (suc n) (Bᵈ d n x) ≈ 1#
ΣB zero    n x = refl
ΣB (suc d) n x =
  trans (Σ-cong (suc n) (λ k →
           trans (Σᵛ-*ˡ d (suc n) (b n k (x 0)) (Bᵈ d n (λ i → x (suc i))))
           (trans (*-cong refl (ΣB d n (λ i → x (suc i))))
                  (*-comm (b n k (x 0)) 1#))))
        (S-1 n (x 0))

-- The grid point v·h, and squared distances.
grid : A → Vertex → Point
grid h v i = fromℕ (v i) * h

Dist : ℕ → Point → Point → A
Dist zero    x y = 0#
Dist (suc d) x y = (((y 0 - x 0) * (y 0 - x 0)) + Dist d (λ i → x (suc i)) (λ i → y (suc i)))

Dist-nonneg : ∀ d x y → 0# ≤ Dist d x y
Dist-nonneg zero    x y = ≤-refl
Dist-nonneg (suc d) x y = 0≤+0≤ (square-nonneg _) (Dist-nonneg d _ _)

Dist-≥ : ∀ d x y i → i ℕ.< d → ((y i - x i) * (y i - x i)) ≤ Dist d x y
Dist-≥ (suc d) x y zero    _ =
  ≤-respˡ-≈ (+-identityʳ _) (+-mono-≤ˡ _ (Dist-nonneg d _ _))
Dist-≥ (suc d) x y (suc i) (s≤s i<d) =
  ≤-respˡ-≈ (+-identityˡ _) (+-mono-≤ _ (square-nonneg (y 0 - x 0)))
  |> λ p → ≤-trans (Dist-≥ d _ _ i i<d) p
  where
  _|>_ : ∀ {p q} {P : Set p} {Q : Set q} → P → (P → Q) → Q
  x |> f = f x

Var : ℕ → A → Point → A
Var zero    h x = 0#
Var (suc d) h x = ((h * (x 0 * (1# - x 0))) + Var d h (λ i → x (suc i)))

Var≤ : ∀ d {h x} → 0# ≤ h → Unit d x → Var d h x ≤ (fromℕ d * h)
Var≤ zero    {h} 0≤h x∈ = ≤-respʳ-≈ (sym (zeroˡ h)) ≤-refl
Var≤ (suc d) {h} {x} 0≤h x∈ =
  ≤-respʳ-≈ (solve 2 (λ h D → h :+ (D :* h) := (con (+ 1) :+ D) :* h) refl h (fromℕ d))
    (+-mono-≤-≤ (≤-respʳ-≈ (*-identityʳ h)
                  (≤-respˡ-≈ (*-comm _ h) (≤-respʳ-≈ (*-comm 1# h)
                    (*-mono-≤-nonneg 0≤h (x[1-x]≤1 (lo∈ x∈ 0 (s≤s z≤n)) (hi∈ x∈ 0 (s≤s z≤n)))))))
                (Var≤ d 0≤h (tail∈ x∈)))

ΣBD : ∀ d n {h} x → (fromℕ n * h) ≈ 1# →
      Σᵛ d (suc n) (λ v → Bᵈ d n x v * Dist d x (grid h v)) ≈ Var d h x
ΣBD zero    n x nh = zeroʳ 1#
ΣBD (suc d) n {h} x nh =
  trans (Σ-cong (suc n) per-k)
  (trans (Σ-+ _ _ (suc n))
  (+-cong (S-dev n (x 0) nh)
          (trans (Σ-*ˡ V _ (suc n)) (trans (*-cong refl (S-1 n (x 0))) (*-identityʳ V)))))
  where
  x′ = λ i → x (suc i)
  V = Var d h x′

  per-k : ∀ k → Σᵛ d (suc n) (λ v → Bᵈ (suc d) n x (k ∷ᶠ v) * Dist (suc d) x (grid h (k ∷ᶠ v)))
               ≈ ((dev h (x 0) k * b n k (x 0)) + (V * (1# * b n k (x 0))))
  per-k k =
    trans (Σᵛ-cong d (suc n) (λ v →
             solve 4 (λ c B D′ e → (c :* B) :* (e :+ D′) := ((e :* c) :* B) :+ (c :* (B :* D′)))
                   refl (b n k (x 0)) (Bᵈ d n x′ v) (Dist d x′ (grid h v)) (dev h (x 0) k)))
    (trans (Σᵛ-+ d (suc n) _ _)
    (+-cong (trans (Σᵛ-*ˡ d (suc n) _ (Bᵈ d n x′)) (trans (*-cong refl (ΣB d n x′)) (*-identityʳ _)))
            (trans (Σᵛ-*ˡ d (suc n) (b n k (x 0)) _)
            (trans (*-cong refl (ΣBD d n x′ nh))
                   (solve 2 (λ c V → c :* V := V :* (con (+ 1) :* c)) refl (b n k (x 0)) V)))))

------------------------------------------------------------------------
-- The error at one vertex

-- x and y are δ-close, or some coordinate is δ-far (under ¬¬).
close-or-far : ∀ d δ x y →
  DoubleNegation (Close d δ x y ⊎ Σ[ i ∈ ℕ ] (i ℕ.< d × δ < ∣ x i - y i ∣))
close-or-far zero    δ x y k = k (inj₁ (λ i ()))
close-or-far (suc d) δ x y k =
  ≤⊎>-¬¬ ∣ x 0 - y 0 ∣ δ λ
    { (inj₂ far) → k (inj₂ (0 , s≤s z≤n , far))
    ; (inj₁ c₀)  → close-or-far d δ (λ i → x (suc i)) (λ i → y (suc i)) λ
        { (inj₁ cl)             → k (inj₁ (shift c₀ cl))
        ; (inj₂ (i , i<d , fr)) → k (inj₂ (suc i , s≤s i<d , fr)) } }
  where
  shift : ∣ x 0 - y 0 ∣ ≤ δ → Close d δ (λ i → x (suc i)) (λ i → y (suc i)) → Close (suc d) δ x y
  shift c₀ cl zero    _         = c₀
  shift c₀ cl (suc i) (s≤s i<d) = cl i i<d

term-bound : ∀ d (f : Point → A) {x y M ε δ W} →
  (∀ z → Unit d z → ∣ f z ∣ ≤ M) → Unit d x → Unit d y →
  (Close d δ x y → ∣ f x - f y ∣ ≤ ε) → 0# ≤ ε → 0# ≤ δ → 0# ≤ W → (W * δ) ≈ 1# →
  ∣ f x - f y ∣ ≤ (ε + (((M + M) * (W * W)) * Dist d x y))
term-bound d f {x} {y} {M} {ε} {δ} {W} bnd x∈ y∈ est 0≤ε 0≤δ 0≤W Wδ≈1 =
  ¬¬-≤ (close-or-far d δ x y) λ
    { (inj₁ close)          → ≤-trans (est close) (≤-respˡ-≈ (+-identityʳ ε) (+-mono-≤ˡ ε 0≤CD))
    ; (inj₂ (i , i<d , far)) → ≤-trans (∣-∣≤ (bnd x x∈) (bnd y y∈))
                                 (≤-trans (2M≤CD i i<d far) (≤-respˡ-≈ (+-identityˡ _) (+-mono-≤ _ 0≤ε))) }
  where
  0≤M = 0≤bound (bnd x x∈)
  0≤2M = 0≤+0≤ 0≤M 0≤M
  0≤WW = 0≤*0≤ 0≤W 0≤W
  0≤CD = 0≤*0≤ (0≤*0≤ 0≤2M 0≤WW) (Dist-nonneg d x y)

  2M≤CD : ∀ i → i ℕ.< d → δ < ∣ x i - y i ∣ → (M + M) ≤ (((M + M) * (W * W)) * Dist d x y)
  2M≤CD i i<d far =
    ≤-respˡ-≈ (*-identityʳ (M + M))
    (≤-respʳ-≈ (sym (*-assoc (M + M) (W * W) (Dist d x y)))
    (≤-respˡ-≈ (*-comm 1# (M + M)) (≤-respʳ-≈ (*-comm _ (M + M))
      (*-mono-≤-nonneg 0≤2M (≤-trans 1≤WWsq (≤-respˡ-≈ (*-comm _ _) (≤-respʳ-≈ (*-comm _ _)
         (*-mono-≤-nonneg 0≤WW (Dist-≥ d x y i i<d)))))))))
    where
    ax = ∣ x i - y i ∣
    δ≤ax = <⇒≤ far
    0≤ax = 0≤∣x∣ (x i - y i)
    δδ≤aa : (δ * δ) ≤ (ax * ax)
    δδ≤aa = ≤-trans (*-mono-≤-nonneg 0≤δ δ≤ax)
                    (≤-respˡ-≈ (*-comm δ ax) (≤-respʳ-≈ (*-comm ax ax) (*-mono-≤-nonneg 0≤ax δ≤ax)))
    1≤WWsq : 1# ≤ ((W * W) * ((y i - x i) * (y i - x i)))
    1≤WWsq =
      ≤-respˡ-≈ (trans (solve 2 (λ W δ → (W :* W) :* (δ :* δ) := (W :* δ) :* (W :* δ)) refl W δ)
                       (trans (*-cong Wδ≈1 Wδ≈1) (*-identityʳ 1#)))
      (≤-respʳ-≈ (*-cong refl (sym ([y-x]²≈∣x-y∣² (x i) (y i))))
        (≤-respˡ-≈ (*-comm _ _) (≤-respʳ-≈ (*-comm _ _) (*-mono-≤-nonneg 0≤WW δδ≤aa))))

------------------------------------------------------------------------
-- The Bernstein polynomial and its error

-- Degree suc m, step h = 1/[1+ m ] (given here as any h with (m+1)·h = 1).
Bern : ℕ → ℕ → A → (Point → A) → Point → A
Bern d n h f x = Σᵛ d (suc n) (λ v → f (grid h v) * Bᵈ d n x v)

grid∈ : ∀ d n {h} → 0# ≤ h → (fromℕ n * h) ≈ 1# → ∀ v → (∀ i → i ℕ.< d → v i ℕ.< suc n) →
        Unit d (grid h v)
grid∈ d n {h} 0≤h nh v hv i i<d =
  mk∈ (0≤*0≤ (0≤fromℕ (v i)) 0≤h)
      (≤-respʳ-≈ nh (*-mono-≤-nonneg 0≤h (fromℕ-mono-≤ (ℕP.≤-pred (hv i i<d)))))


bern-bound : ∀ d n (f : Point → A) {h M ε δ W} → 0# ≤ h → (fromℕ n * h) ≈ 1# →
  (∀ z → Unit d z → ∣ f z ∣ ≤ M) →
  (∀ x y → Unit d x → Unit d y → Close d δ x y → ∣ f x - f y ∣ ≤ ε) →
  0# ≤ ε → 0# ≤ δ → 0# ≤ W → (W * δ) ≈ 1# →
  ∀ x → Unit d x → ∣ f x - Bern d n h f x ∣ ≤ (ε + (((M + M) * (W * W)) * (fromℕ d * h)))
bern-bound d n f {h} {M} {ε} {δ} {W} 0≤h nh bnd est 0≤ε 0≤δ 0≤W Wδ≈1 x x∈ =
  ∣∣≤-resp-≈ (sym diff≈)
  (≤-trans (Σᵛ-∣∣≤ d K _)
  (≤-trans (Σᵛ-mono< d K per-v)
  (≤-respˡ-≈ (sym sum≈)
    (+-mono-≤ˡ ε (≤-respˡ-≈ (*-comm _ _) (≤-respʳ-≈ (*-comm _ _)
       (*-mono-≤-nonneg (0≤*0≤ (0≤+0≤ 0≤M 0≤M) (0≤*0≤ 0≤W 0≤W)) (Var≤ d 0≤h x∈))))))))
  where
  K = suc n
  B = Bᵈ d n x
  C = (M + M) * (W * W)
  0≤M = 0≤bound (bnd x x∈)

  diff≈ : (f x - Bern d n h f x) ≈ Σᵛ d K (λ v → (f x - f (grid h v)) * B v)
  diff≈ = begin
    f x - Bern d n h f x
      ≈⟨ +-cong (sym (trans (Σᵛ-*ˡ d K (f x) B) (trans (*-cong refl (ΣB d n x)) (*-identityʳ (f x))))) refl ⟩
    (Σᵛ d K (λ v → f x * B v) - Bern d n h f x)
      ≈⟨ sym (Σᵛ-- d K _ _) ⟩
    Σᵛ d K (λ v → (f x * B v) - (f (grid h v) * B v))
      ≈⟨ Σᵛ-cong d K (λ v → solve 3 (λ a c B → (a :* B) :- (c :* B) := (a :- c) :* B) refl (f x) (f (grid h v)) (B v)) ⟩
    Σᵛ d K (λ v → (f x - f (grid h v)) * B v) ∎

  per-v : ∀ v → (∀ i → i ℕ.< d → v i ℕ.< K) →
          ∣ (f x - f (grid h v)) * B v ∣ ≤ ((ε * B v) + (C * (B v * Dist d x (grid h v))))
  per-v v hv =
    ≤-respˡ-≈ (sym (trans (∣x*y∣≈∣x∣*∣y∣ _ _) (*-cong refl (0≤⇒∣x∣≈x (Bᵈ-nonneg d n x∈ v)))))
    (≤-respʳ-≈ (solve 4 (λ e C D B → (e :+ (C :* D)) :* B := (e :* B) :+ (C :* (B :* D)))
                      refl ε C (Dist d x (grid h v)) (B v))
      (*-mono-≤-nonneg (Bᵈ-nonneg d n x∈ v)
        (term-bound d f bnd x∈ (grid∈ d n 0≤h nh v hv) (est x (grid h v) x∈ (grid∈ d n 0≤h nh v hv))
                    0≤ε 0≤δ 0≤W Wδ≈1)))

  sum≈ : Σᵛ d K (λ v → (ε * B v) + (C * (B v * Dist d x (grid h v)))) ≈ (ε + (C * Var d h x))
  sum≈ = trans (Σᵛ-+ d K _ _)
         (+-cong (trans (Σᵛ-*ˡ d K ε B) (trans (*-cong refl (ΣB d n x)) (*-identityʳ ε)))
                 (trans (Σᵛ-*ˡ d K C _) (*-cong refl (ΣBD d n x nh))))

------------------------------------------------------------------------
-- Boundedness on the unit box

bounded : IsArchimedean → ∀ d (f : Point → A) (ω : ℕ → ℕ) →
          Σ[ Mₙ ∈ ℕ ] (Est d f ω → ∀ z → Unit d z → ∣ f z ∣ ≤ fromℕ Mₙ)
bounded arch d f ω =
  proj₁ (bound-ℕ arch R) , λ est z z∈ → ≤-trans (bnd est z z∈) (proj₂ (bound-ℕ arch R))
  where
  w = ω 0
  δ = 1/[1+ w ]
  m = suc w
  0≤δ = 0≤1/[1+] w

  R : A
  R = (((∣ f 0ᵖ ∣ + 1#) + (Σ[< m ] (λ _ → 1#))) + 1#)

  0∈ : Unit d 0ᵖ
  0∈ i _ = mk∈ ≤-refl (<⇒≤ 0<1)

  bnd : Est d f ω → ∀ z → Unit d z → ∣ f z ∣ ≤ R
  bnd est z z∈ =
    ∣∣≤-resp-≈ split (∣+∣≤ (∣+∣≤ (∣+∣≤ ≤-refl c₀) tele) cₘ)
    where
    p : ℕ → Point
    p j i = (fromℕ j * δ) * z i

    p∈ : ∀ j → j ℕ.≤ m → Unit d (p j)
    p∈ j j≤m i i<d =
      mk∈ (0≤*0≤ (0≤*0≤ (0≤fromℕ j) 0≤δ) (lo∈ z∈ i i<d))
          (≤-respˡ-≈ (*-comm (z i) _)
            (≤-trans (*-mono-≤-nonneg (0≤*0≤ (0≤fromℕ j) 0≤δ) (hi∈ z∈ i i<d))
              (≤-respˡ-≈ (sym (*-identityˡ _))
                (≤-respʳ-≈ (1/[1+]-inverse w) (*-mono-≤-nonneg 0≤δ (fromℕ-mono-≤ j≤m))))))

    ≤1 : ∀ {x y} → ∣ f x - f y ∣ ≤ 1/[1+ 0 ] → ∣ f x - f y ∣ ≤ 1#
    ≤1 le = ≤-trans le (1/[1+]≤1 0)

    c₀ : ∣ f (p 0) - f 0ᵖ ∣ ≤ 1#
    c₀ = ≤1 (est 0 (p 0) 0ᵖ (p∈ 0 z≤n) 0∈ (λ i _ →
           ≈0⇒∣∣≤ (solve 2 (λ δ z → ((con (+ 0) :* δ) :* z) :- con (+ 0) := con (+ 0)) refl δ (z i)) 0≤δ))

    cₘ : ∣ f z - f (p m) ∣ ≤ 1#
    cₘ = ≤1 (est 0 z (p m) z∈ (p∈ m ℕP.≤-refl) (λ i _ →
           ≈0⇒∣∣≤ (trans (+-cong refl (-‿cong (trans (*-cong (1/[1+]-inverse w) refl) (*-identityˡ (z i)))))
                            (-‿inverseʳ (z i))) 0≤δ))

    step : ∀ j → j ℕ.< m → ∣ f (p (suc j)) - f (p j) ∣ ≤ 1#
    step j j<m = ≤1 (est 0 (p (suc j)) (p j) (p∈ (suc j) j<m) (p∈ j (ℕP.<⇒≤ j<m)) (λ i i<d →
      ∣∣≤-resp-≈ (sym (solve 3 (λ J δ z → ((((con (+ 1) :+ J) :* δ) :* z) :- ((J :* δ) :* z)) := z :* δ)
                              refl (fromℕ j) δ (z i)))
        (≤-respʳ-≈ (*-identityˡ δ)
          (≤-respˡ-≈ (sym (0≤⇒∣x∣≈x (0≤*0≤ (lo∈ z∈ i i<d) 0≤δ)))
            (*-mono-≤-nonneg 0≤δ (hi∈ z∈ i i<d))))))

    tele : ∣ f (p m) - f (p 0) ∣ ≤ (Σ[< m ] (λ _ → 1#))
    tele = ∣∣≤-resp-≈ (Σ-telescope (λ j → f (p j)) m)
             (≤-trans (Σ-∣∣≤ _ m) (Σ-mono< m step))

    split : (((f 0ᵖ + (f (p 0) - f 0ᵖ)) + (f (p m) - f (p 0))) + (f z - f (p m))) ≈ f z
    split = solve 4 (λ a b c e → ((a :+ (b :- a)) :+ (c :- b)) :+ (e :- c) := e)
                  refl (f 0ᵖ) (f (p 0)) (f (p m)) (f z)

------------------------------------------------------------------------
-- The theorem on the unit box

-- The degree is computed from ω alone; the bound then holds for any f
-- with the estimate Est d f ω.
bernstein′ : IsArchimedean → ∀ d (f : Point → A) (ω : ℕ → ℕ) →
             ∀ n → Σ[ m ∈ ℕ ] (Est d f ω → Within d n 0ᵖ 1ᵖ f (Bern d (suc m) 1/[1+ m ] f))
bernstein′ arch d f ω n = m , within
  where
  e = n ⊗ 1
  w = ω e
  Mₙ = proj₁ (bounded arch d f ω)
  k = ((2 ℕ.* Mₙ) ℕ.* (suc w ℕ.* suc w)) ℕ.* d
  m = e ⊗ k
  h = 1/[1+ m ]
  M = fromℕ Mₙ
  W = fromℕ (suc w)

  k≈ : fromℕ k ≈ (((fromℕ 2 * M) * (W * W)) * fromℕ d)
  k≈ = trans (fromℕ-* ((2 ℕ.* Mₙ) ℕ.* (suc w ℕ.* suc w)) d)
         (*-cong (trans (fromℕ-* (2 ℕ.* Mₙ) (suc w ℕ.* suc w))
                        (*-cong (fromℕ-* 2 Mₙ) (fromℕ-* (suc w) (suc w)))) refl)

  Ck≈ : ((((M + M) * (W * W)) * (fromℕ d * h))) ≈ (fromℕ k * h)
  Ck≈ = trans (solve 4 (λ M W D h → ((M :+ M) :* (W :* W)) :* (D :* h)
                                 := ((((con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* M) :* (W :* W)) :* D) :* h)
                     refl M W (fromℕ d) h)
              (*-cong (sym k≈) refl)

  tail≤ : (((M + M) * (W * W)) * (fromℕ d * h)) ≤ 1/[1+ e ]
  tail≤ = ≤-respˡ-≈ (sym Ck≈)
            (≤-respʳ-≈ (1/[1+]-⊗ e k)
              (*-mono-≤-nonneg (0≤1/[1+] m)
                (≤-respˡ-≈ (+-identityˡ (fromℕ k)) (+-mono-≤ (fromℕ k) (<⇒≤ 0<1)))))

  within : Est d f ω → Within d n 0ᵖ 1ᵖ f (Bern d (suc m) h f)
  within est x x∈ =
    ≤-trans (bern-bound d (suc m) f {h} {M} {1/[1+ e ]} {1/[1+ w ]} {W}
               (0≤1/[1+] m) (1/[1+]-inverse m) (proj₂ (bounded arch d f ω) est)
               (λ x y x∈ y∈ c → est e x y x∈ y∈ c)
               (0≤1/[1+] e) (0≤1/[1+] w) (0≤fromℕ (suc w)) (1/[1+]-inverse w) x x∈)
            (≤-respʳ-≈ (1/[1+]-half n) (+-mono-≤ˡ 1/[1+ e ] tail≤))

bernstein : IsArchimedean → ∀ d (f : Point → A) → IsUniformlyContinuousᴮ d 0ᵖ 1ᵖ f →
            ∀ n → Σ[ m ∈ ℕ ] Within d n 0ᵖ 1ᵖ f (Bern d (suc m) 1/[1+ m ] f)
bernstein arch d f uc n =
  proj₁ (bernstein′ arch d f ω n) , proj₂ (bernstein′ arch d f ω n) est
  where open IsUniformlyContinuousᴮ uc

------------------------------------------------------------------------
-- General boxes

-- A bound on the box's widths: u i − l i ≤ spread d l u for i < d.
spread : ℕ → Point → Point → A
spread zero    l u = 0#
spread (suc d) l u = (u 0 - l 0) ⊔ spread d (λ i → l (suc i)) (λ i → u (suc i))

spread-≥ : ∀ d l u i → i ℕ.< d → (u i - l i) ≤ spread d l u
spread-≥ (suc d) l u zero    _         = x≤x⊔y _ _
spread-≥ (suc d) l u (suc i) (s≤s i<d) =
  ≤-trans (spread-≥ d (λ i → l (suc i)) (λ i → u (suc i)) i i<d) (y≤x⊔y _ _)

-- [0, 1]ᵈ onto the box by y ↦ (l + K·y) ⊓ u, and back by x ↦ (x − l)/K, for
-- K = K′ + 1 ≥ u − l.  Nothing divides by u − l, and the clamp needs no
-- case: it keeps the modulus, scaled by K.
stretch : Point → Point → ℕ → Point → Point
stretch l u K′ y i = (l i + (fromℕ (suc K′) * y i)) ⊓ u i

shrink : Point → ℕ → Point → Point
shrink l K′ x i = (x i - l i) * 1/[1+ K′ ]

-- The Bernstein polynomial of f on the box, of degree m + 1: a polynomial
-- in x, since shrink is affine.
Bernᴮ : ℕ → Point → Point → ℕ → ℕ → (Point → A) → Point → A
Bernᴮ d l u K′ m f x = Bern d (suc m) 1/[1+ m ] (λ y → f (stretch l u K′ y)) (shrink l K′ x)

module _ (d : ℕ) {l u : Point} (K′ : ℕ) where

  private
    K = fromℕ (suc K′)
    κ = 1/[1+ K′ ]

  stretch∈ : (∀ i → i ℕ.< d → l i ≤ u i) → ∀ {y} → Unit d y → _∈ᴮ[_,_] {d} (stretch l u K′ y) l u
  stretch∈ lu y∈ i i<d =
    mk∈ (⊓-glb (≤-respˡ-≈ (+-identityʳ (l i)) (+-mono-≤ˡ (l i) (0≤*0≤ (0≤fromℕ (suc K′)) (lo∈ y∈ i i<d))))
               (lu i i<d))
        (x⊓y≤y _ _)

  stretch-close : ∀ k {y y′} → Close d 1/[1+ k ⊗ K′ ] y y′ →
                  Close d 1/[1+ k ] (stretch l u K′ y) (stretch l u K′ y′)
  stretch-close k {y} {y′} c i i<d =
    ∣x⊓u-y⊓u∣≤
      (∣∣≤-resp-≈ (solve 4 (λ K l y y′ → K :* (y :- y′) := (l :+ (K :* y)) :- (l :+ (K :* y′)))
                         refl K (l i) (y i) (y′ i))
        (≤-respʳ-≈ (1/[1+]-⊗ k K′) (∣*∣≤ (∣∣≤-nonneg (0≤fromℕ (suc K′))) (c i i<d))))

  shrink∈ : (∀ i → i ℕ.< d → (u i - l i) ≤ K) → ∀ {x} → _∈ᴮ[_,_] {d} x l u → Unit d (shrink l K′ x)
  shrink∈ w {x} x∈ i i<d =
    mk∈ (0≤*0≤ (≤⇒0≤- (_∈[_,_].lo (x∈ i i<d))) (0≤1/[1+] K′))
        (≤-respʳ-≈ (1/[1+]-inverse K′)
          (*-mono-≤-nonneg (0≤1/[1+] K′) (≤-trans (+-mono-≤ (- l i) (_∈[_,_].hi (x∈ i i<d))) (w i i<d))))

  -- Back and forth is the identity on the box.
  stretch-shrink : ∀ {x δ} → _∈ᴮ[_,_] {d} x l u → 0# ≤ δ → Close d δ x (stretch l u K′ (shrink l K′ x))
  stretch-shrink {x} x∈ 0≤δ i i<d =
    ≈0⇒∣∣≤ (trans (+-cong refl (-‿cong back)) (-‿inverseʳ (x i))) 0≤δ
    where
    lin : (l i + (K * ((x i - l i) * κ))) ≈ x i
    lin = trans (solve 4 (λ l x K κ → l :+ (K :* ((x :- l) :* κ)) := l :+ ((x :- l) :* (K :* κ)))
                       refl (l i) (x i) K κ)
          (trans (+-cong refl (*-cong refl (1/[1+]-inverse K′)))
                 (solve 2 (λ l x → l :+ ((x :- l) :* con (+ 1)) := x) refl (l i) (x i)))

    back : stretch l u K′ (shrink l K′ x) i ≈ x i
    back = trans (⊓-cong lin refl) (x≤y⇒x⊓y≈x (_∈[_,_].hi (x∈ i i<d)))

-- Every uniformly continuous f on Πᵢ [lᵢ, uᵢ] is within 1/[1+ n ] of a
-- Bernstein polynomial.  No l ≤ u is assumed: each x of the box gives it,
-- and the degree does not depend on it.
bernstein-box : IsArchimedean → ∀ d l u (f : Point → A) → IsUniformlyContinuousᴮ d l u f →
                ∀ n → Σ[ K′ ∈ ℕ ] Σ[ m ∈ ℕ ] Within d n l u f (Bernᴮ d l u K′ m f)
bernstein-box arch d l u f uc n = K′ , m , within
  where
  open IsUniformlyContinuousᴮ uc
  e = n ⊗ 1
  K′ = proj₁ (bound-ℕ arch (spread d l u))
  g = λ y → f (stretch l u K′ y)
  ωg = λ k → ω k ⊗ K′
  m = proj₁ (bernstein′ arch d g ωg e)

  width : ∀ i → i ℕ.< d → (u i - l i) ≤ fromℕ (suc K′)
  width i i<d = ≤-trans (spread-≥ d l u i i<d)
                  (≤-trans (proj₂ (bound-ℕ arch (spread d l u))) (fromℕ-mono-≤ (ℕP.n≤1+n K′)))

  estg : (∀ i → i ℕ.< d → l i ≤ u i) → Est d g ωg
  estg lu k y y′ y∈ y′∈ c =
    est k (stretch l u K′ y) (stretch l u K′ y′) (stretch∈ d K′ lu y∈) (stretch∈ d K′ lu y′∈)
        (stretch-close d K′ (ω k) c)

  within : Within d n l u f (Bernᴮ d l u K′ m f)
  within x x∈ =
    ∣∣≤-resp-≈ split (≤-respʳ-≈ (1/[1+]-half n) (∣+∣≤ near (proj₂ (bernstein′ arch d g ωg e) (estg lu) y y∈)))
    where
    lu : ∀ i → i ℕ.< d → l i ≤ u i
    lu i i<d = ≤-trans (_∈[_,_].lo (x∈ i i<d)) (_∈[_,_].hi (x∈ i i<d))

    y = shrink l K′ x
    y∈ = shrink∈ d K′ width x∈
    P = Bern d (suc m) 1/[1+ m ] g y

    near : ∣ f x - g y ∣ ≤ 1/[1+ e ]
    near = est e x (stretch l u K′ y) x∈ (stretch∈ d K′ lu y∈) (stretch-shrink d K′ x∈ (0≤1/[1+] (ω e)))

    split : ((f x - g y) + (g y - P)) ≈ (f x - P)
    split = solve 3 (λ a b c → (a :- b) :+ (b :- c) := a :- c) refl (f x) (g y) P
