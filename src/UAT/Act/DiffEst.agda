{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Differences of a smooth function (UAT.md, phase 7, step 6): the
-- estimate  Δ[ k ] η f₀ ≈ ηᵏ fₖ  for a chain of derivatives.
--
--   Δ-derivative, Δ[]-derivative
--       the difference with step η of a function with derivative h′ on
--       an interval has the difference of h′ as derivative on every
--       smaller interval that the shifted points stay in: Δ[ j ] η h has
--       derivative Δ[ j ] η h′ on [ p , q ] when l + j ρ ≤ p and
--       q + j ρ ≤ u, for ∣ η ∣ ≤ ρ
--   Chain l u k f
--       f 0, …, f k, with f i′ = f (suc i) uniformly on [ l , u ]:
--       IsDerivative l u (f i) (f (suc i)) for every i < k
--   Est l u k f, est
--       for every ε = 1/[1+ n ] there is a modulus m such that for
--       every radius ρ ≤ 1/[1+ m ], every step ∣ η ∣ ≤ ρ and every y with
--       y ± k ρ in [ l , u ] (a ball: the step may have either sign),
--           ∣ Δ[ k ] η (f 0) y − ηᵏ · f k y ∣ ≤ ε · ρᵏ
--
-- The first-order bound does not give the k-th by itself (the remainder
-- of Δ_η g = η g′ + r is only o(η), and Δ_η^{k−1} r is not o(ηᵏ) without
-- more smoothness); the proof is by the mean-value inequality
-- (Upstream.Derivative.MeanValue).  With
--     g = Δ[ k ] η f₀ − ηᵏ fₖ ,   g′ = Δ[ k ] η f₁ − ηᵏ fₖ₊₁ ,
-- the induction hypothesis for the chain f₁, …, fₖ₊₁ bounds g′ by
-- ε₁ ρᵏ on the window [ y − ρ , y + ρ ], so ∣ g (y + η) − g y ∣ ≤ ε₁ ρᵏ ρ;
-- and
--     Δ[ k+1 ] η f₀ y − ηᵏ⁺¹ fₖ₊₁ y
--       = (g (y + η) − g y) + ηᵏ · (fₖ (y + η) − fₖ y − η fₖ₊₁ y) ,
-- where the last factor is at most ε₂ ∣ η ∣ by the derivative estimate for
-- fₖ.  No uniform continuity of fₖ is needed (the plan's step 6 assumed
-- it), and no l < u.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.DiffEst
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤-≤; +-mono-≤ˡ; *-mono-≤-nonneg; -‿anti-≤; 0≤+0≤; -‿involutive)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣+∣≤; ∣-∣≤; ∣*∣≤; ∣∣≤-resp-≈; ∣∣≤-intro; ∣∣≤-lower; ∣∣≤-upper; ∣∣-cong; 0≤∣x∣; 0≤*0≤;
         *-mono-≤ˡ; ∣x-y∣≈∣y-x∣; ∣-x∣≈∣x∣; ∣∣≤-nonneg; 0≤-⇒≤; ≤⇒0≤-)
open import Upstream.Field.Abs F L using (≈0⇒∣∣≤)
open import Data.Real.Abstract.Derivative.Base F L using (IsDerivative; _∈[_,_]; mk∈)
open import Data.Real.Abstract.Derivative.Rules F L using (derivative-+; derivative-neg; derivative-const-*)
open import Data.Real.Abstract.Derivative.Theorems F L using (derivative-mono)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; 0≤1/[1+]; 1/[1+]-half; 1/[1+]≤1; shrink-ˡ; shrink-ʳ)
open import Upstream.Derivative.MeanValue F L using (mvi-abs)

open import UAT.Act.Base F L using (Fun; Δ; Δ[_])
open import UAT.Act.Diff F L using (pow; pow-nonneg; pow-bound; ≤+nonneg)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Derivatives of differences

-- Δ η has derivative Δ η h′ on [ p , q ] when h is differentiable on a
-- larger interval that contains [ p , q ] and its translate by η.
Δ-derivative : ∀ {p′ q′ p q h h′} η → IsDerivative p′ q′ h h′ →
               p′ ≤ p → q ≤ q′ → p′ ≤ (p + η) → (q + η) ≤ q′ →
               IsDerivative p q (Δ η h) (Δ η h′)
Δ-derivative {p′} {q′} {p} {q} {h} {h′} η D p′≤p q≤q′ p′≤p+η q+η≤q′ = record { ω = ω′ ; est = est′ }
  where
  open IsDerivative D renaming (ω to ωD; est to estD)

  ω′ : ℕ → ℕ
  ω′ n = ωD (n ⊗ 1)

  est′ : ∀ n x y → x ∈[ p , q ] → y ∈[ p , q ] → ∣ x - y ∣ ≤ 1/[1+ ω′ n ] →
         ∣ (Δ η h y - Δ η h x) - (Δ η h′ x * (y - x)) ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)
  est′ n x y x∈ y∈ close =
    ≤-respʳ-≈ (trans (+-cong (*-cong refl (∣∣-cong (solve 3 (λ x y η → (y :+ η) :- (x :+ η) := y :- x) refl x y η))) refl)
                     (trans (sym (proj₂ distrib ∣ y - x ∣ 1/[1+ m ] 1/[1+ m ])) (*-cong (1/[1+]-half n) refl)))
      (∣∣≤-resp-≈ eq (∣-∣≤ E₁ E₂))
    where
    m = n ⊗ 1

    x∈′ : x ∈[ p′ , q′ ]
    x∈′ = mk∈ (≤-trans p′≤p (_∈[_,_].lo x∈)) (≤-trans (_∈[_,_].hi x∈) q≤q′)

    y∈′ : y ∈[ p′ , q′ ]
    y∈′ = mk∈ (≤-trans p′≤p (_∈[_,_].lo y∈)) (≤-trans (_∈[_,_].hi y∈) q≤q′)

    xη∈ : (x + η) ∈[ p′ , q′ ]
    xη∈ = mk∈ (≤-trans p′≤p+η (+-mono-≤-≤ (_∈[_,_].lo x∈) ≤-refl)) (≤-trans (+-mono-≤-≤ (_∈[_,_].hi x∈) ≤-refl) q+η≤q′)

    yη∈ : (y + η) ∈[ p′ , q′ ]
    yη∈ = mk∈ (≤-trans p′≤p+η (+-mono-≤-≤ (_∈[_,_].lo y∈) ≤-refl)) (≤-trans (+-mono-≤-≤ (_∈[_,_].hi y∈) ≤-refl) q+η≤q′)

    close₁ : ∣ (x + η) - (y + η) ∣ ≤ 1/[1+ ωD m ]
    close₁ = ≤-respˡ-≈ (∣∣-cong (solve 3 (λ x y η → x :- y := (x :+ η) :- (y :+ η)) refl x y η)) close

    E₁ : ∣ (h (y + η) - h (x + η)) - (h′ (x + η) * ((y + η) - (x + η))) ∣ ≤ (1/[1+ m ] * ∣ (y + η) - (x + η) ∣)
    E₁ = estD m (x + η) (y + η) xη∈ yη∈ close₁

    E₂ : ∣ (h y - h x) - (h′ x * (y - x)) ∣ ≤ (1/[1+ m ] * ∣ y - x ∣)
    E₂ = estD m x y x∈′ y∈′ close

    eq : ((((h (y + η) - h (x + η)) - (h′ (x + η) * ((y + η) - (x + η))))) - ((h y - h x) - (h′ x * (y - x))))
         ≈ ((Δ η h y - Δ η h x) - (Δ η h′ x * (y - x)))
    eq = solve 9 (λ hyη hxη p′η hy hx p′ y x η →
           (hyη :- hxη) :- p′η :* ((y :+ η) :- (x :+ η)) :- ((hy :- hx) :- p′ :* (y :- x))
           := ((hyη :- hy) :- (hxη :- hx)) :- (p′η :- p′) :* (y :- x))
           refl (h (y + η)) (h (x + η)) (h′ (x + η)) (h y) (h x) (h′ x) y x η

-- Iterated: a ball of radius j ρ around [ p , q ] inside [ l , u ].
Δ[]-derivative : ∀ {l u h h′} η ρ → ∣ η ∣ ≤ ρ → ∀ j → IsDerivative l u h h′ → ∀ {p q} →
                 (l + (fromℕ j * ρ)) ≤ p → (q + (fromℕ j * ρ)) ≤ u →
                 IsDerivative p q (Δ[ j ] η h) (Δ[ j ] η h′)
Δ[]-derivative {l} {u} {h} {h′} η ρ ηρ zero D {p} {q} lp qu =
  derivative-mono (≤-respˡ-≈ (solve 2 (λ l ρ → l :+ con (+ 0) :* ρ := l) refl l ρ) lp)
                  (≤-respˡ-≈ (solve 2 (λ q ρ → q :+ con (+ 0) :* ρ := q) refl q ρ) qu) D
Δ[]-derivative {l} {u} {h} {h′} η ρ ηρ (suc j) D {p} {q} lp qu =
  Δ-derivative η (Δ[]-derivative η ρ ηρ j D {p - ρ} {q + ρ} lp′ qu′)
    p-ρ≤p (≤+nonneg 0≤ρ)
    (≤-trans (+-mono-≤ˡ p (≤-respʳ-≈ (-‿involutive η) (-‿anti-≤ (∣∣≤-upper ηρ)))) ≤-refl)
    (+-mono-≤ˡ q (∣∣≤-lower ηρ))
  where
  0≤ρ : 0# ≤ ρ
  0≤ρ = ≤-trans (0≤∣x∣ η) ηρ

  p-ρ≤p : (p - ρ) ≤ p
  p-ρ≤p = 0≤-⇒≤ {p - ρ} {p} (≤-respʳ-≈ (solve 2 (λ p ρ → ρ := p :- (p :- ρ)) refl p ρ) 0≤ρ)

  lp′ : (l + (fromℕ j * ρ)) ≤ (p - ρ)
  lp′ = 0≤-⇒≤ {l + (fromℕ j * ρ)} {p - ρ}
          (≤-respʳ-≈ (solve 4 (λ l p ρ J → p :- (l :+ (con (+ 1) :+ J) :* ρ) := (p :- ρ) :- (l :+ J :* ρ)) refl l p ρ (fromℕ j))
                     (≤⇒0≤- lp))

  qu′ : ((q + ρ) + (fromℕ j * ρ)) ≤ u
  qu′ = ≤-respˡ-≈ (solve 3 (λ q ρ J → q :+ (con (+ 1) :+ J) :* ρ := (q :+ ρ) :+ J :* ρ) refl q ρ (fromℕ j)) qu

------------------------------------------------------------------------
-- The estimate

private
  -ρ≤η : ∀ {η ρ} → ∣ η ∣ ≤ ρ → (- ρ) ≤ η
  -ρ≤η {η} ηρ = ≤-respʳ-≈ (-‿involutive η) (-‿anti-≤ (∣∣≤-upper ηρ))

  pow-le1 : ∀ k {r} → 0# ≤ r → r ≤ 1# → pow r k ≤ 1#
  pow-le1 zero    0≤r r≤1 = ≤-refl
  pow-le1 (suc k) {r} 0≤r r≤1 =
    ≤-trans (*-mono-≤ˡ 0≤r (pow-le1 k 0≤r r≤1)) (≤-trans (≤-reflexive (*-identityʳ r)) r≤1)

  -- one unit of radius moves from the ball around y to the window
  shrink-lo : ∀ {l y ρ} J → (l + (fromℕ (suc J) * ρ)) ≤ y → (l + (fromℕ J * ρ)) ≤ (y - ρ)
  shrink-lo {l} {y} {ρ} J lo =
    0≤-⇒≤ {l + (fromℕ J * ρ)} {y - ρ}
      (≤-respʳ-≈ (solve 4 (λ l y ρ J → y :- (l :+ (con (+ 1) :+ J) :* ρ) := (y :- ρ) :- (l :+ J :* ρ)) refl l y ρ (fromℕ J))
                 (≤⇒0≤- lo))

  shrink-hi : ∀ {u y ρ} J → (y + (fromℕ (suc J) * ρ)) ≤ u → ((y + ρ) + (fromℕ J * ρ)) ≤ u
  shrink-hi {u} {y} {ρ} J hi =
    ≤-respˡ-≈ (solve 3 (λ y ρ J → y :+ (con (+ 1) :+ J) :* ρ := (y :+ ρ) :+ J :* ρ) refl y ρ (fromℕ J)) hi

-- f 0, …, f k with each the derivative of the one before
Chain : A → A → ℕ → (ℕ → Fun) → Set _
Chain l u k f = ∀ i → i ℕ.< k → IsDerivative l u (f i) (f (suc i))

Est : A → A → ℕ → (ℕ → Fun) → Set _
Est l u k f = ∀ n → Σ[ m ∈ ℕ ] ∀ ρ η y → 0# ≤ ρ → ρ ≤ 1/[1+ m ] → ∣ η ∣ ≤ ρ →
                (l + (fromℕ k * ρ)) ≤ y → (y + (fromℕ k * ρ)) ≤ u →
                ∣ Δ[ k ] η (f 0) y - (pow η k * f k y) ∣ ≤ (1/[1+ n ] * pow ρ k)

module _ (arch : IsArchimedean) {l u : A} where

  est-step : ∀ k f → Chain l u (suc k) f → Est l u k (λ i → f (suc i)) → Est l u (suc k) f
  est-step k f ch IH n = (m₁ ℕ.+ ω₂) , body
    where
    n′ = n ⊗ 1
    ε₁ = 1/[1+ n′ ]

    m₁ = proj₁ (IH n′)
    D0 = ch 0 (s≤s ℕ.z≤n)
    Dk = ch k (ℕP.n<1+n k)
    ω₂ = IsDerivative.ω Dk n′

    body : ∀ ρ η y → 0# ≤ ρ → ρ ≤ 1/[1+ m₁ ℕ.+ ω₂ ] → ∣ η ∣ ≤ ρ →
           (l + (fromℕ (suc k) * ρ)) ≤ y → (y + (fromℕ (suc k) * ρ)) ≤ u →
           ∣ Δ[ suc k ] η (f 0) y - (pow η (suc k) * f (suc k) y) ∣ ≤ (1/[1+ n ] * pow ρ (suc k))
    body ρ η y 0≤ρ ρ≤m ηρ lo hi =
      ≤-respʳ-≈ final-eq (∣∣≤-resp-≈ T-eq (∣+∣≤ part₁ part₂))
      where
      ρ≤m₁ : ρ ≤ 1/[1+ m₁ ]
      ρ≤m₁ = shrink-ˡ m₁ ω₂ ρ≤m

      ρ≤ω₂ : ρ ≤ 1/[1+ ω₂ ]
      ρ≤ω₂ = shrink-ʳ m₁ ω₂ ρ≤m

      ρ≤1 : ρ ≤ 1#
      ρ≤1 = ≤-trans ρ≤m (1/[1+]≤1 (m₁ ℕ.+ ω₂))

      kρ : A
      kρ = fromℕ k * ρ

      0≤kρ : 0# ≤ kρ
      0≤kρ = 0≤*0≤ (0≤fromℕ k) 0≤ρ

      -- the window [ p , q ] = [ y - ρ , y + ρ ] and its ball
      lo′ : (l + kρ) ≤ (y - ρ)
      lo′ = shrink-lo k lo

      hi′ : ((y + ρ) + kρ) ≤ u
      hi′ = shrink-hi k hi

      l≤p : l ≤ (y - ρ)
      l≤p = ≤-trans (≤+nonneg 0≤kρ) lo′

      q≤u : (y + ρ) ≤ u
      q≤u = ≤-trans (≤+nonneg 0≤kρ) hi′

      p≤y : (y - ρ) ≤ y
      p≤y = 0≤-⇒≤ {y - ρ} {y} (≤-respʳ-≈ (solve 2 (λ y ρ → ρ := y :- (y :- ρ)) refl y ρ) 0≤ρ)

      y≤q : y ≤ (y + ρ)
      y≤q = ≤+nonneg 0≤ρ

      p≤yη : (y - ρ) ≤ (y + η)
      p≤yη = +-mono-≤ˡ y (-ρ≤η ηρ)

      yη≤q : (y + η) ≤ (y + ρ)
      yη≤q = +-mono-≤ˡ y (∣∣≤-lower ηρ)

      W∈ : ∀ {z} → z ∈[ y - ρ , y + ρ ] → z ∈[ l , u ]
      W∈ (mk∈ a b) = mk∈ (≤-trans l≤p a) (≤-trans b q≤u)

      c : A
      c = pow η k

      ∣c∣≤ρᵏ : ∣ c ∣ ≤ pow ρ k
      ∣c∣≤ρᵏ = pow-bound k ηρ

      bc : ∣ c ∣ ≤ fromℕ 1
      bc = ≤-trans ∣c∣≤ρᵏ (≤-trans (pow-le1 k 0≤ρ ρ≤1) (≤-respʳ-≈ (sym (+-identityʳ 1#)) ≤-refl))

      D0W : IsDerivative (y - ρ) (y + ρ) (Δ[ k ] η (f 0)) (Δ[ k ] η (f 1))
      D0W = Δ[]-derivative η ρ ηρ k D0 lo′ hi′

      DkW : IsDerivative (y - ρ) (y + ρ) (f k) (f (suc k))
      DkW = derivative-mono l≤p q≤u Dk

      Dg : IsDerivative (y - ρ) (y + ρ) (λ x → Δ[ k ] η (f 0) x + (- (c * f k x)))
                                        (λ x → Δ[ k ] η (f 1) x + (- (c * f (suc k) x)))
      Dg = derivative-+ D0W (derivative-neg (derivative-const-* c 1 bc DkW))

      M : A
      M = ε₁ * pow ρ k

      0≤M : 0# ≤ M
      0≤M = 0≤*0≤ (0≤1/[1+] n′) (pow-nonneg k 0≤ρ)

      -- the induction hypothesis bounds g′ on the window
      bd : ∀ z → z ∈[ y - ρ , y + ρ ] → ∣ Δ[ k ] η (f 1) z + (- (c * f (suc k) z)) ∣ ≤ M
      bd z (mk∈ pz zq) =
        proj₂ (IH n′) ρ η z 0≤ρ ρ≤m₁ ηρ (≤-trans lo′ pz) (≤-trans (+-mono-≤-≤ zq ≤-refl) hi′)

      absη : ∣ (y + η) - y ∣ ≈ ∣ η ∣
      absη = ∣∣-cong (solve 2 (λ y η → (y :+ η) :- y := η) refl y η)

      absη′ : ∣ y - (y + η) ∣ ≈ ∣ η ∣
      absη′ = trans (∣∣-cong (solve 2 (λ y η → y :- (y :+ η) := :- η) refl y η)) (∣-x∣≈∣x∣ η)

      part₁ : ∣ (Δ[ k ] η (f 0) (y + η) + (- (c * f k (y + η)))) - (Δ[ k ] η (f 0) y + (- (c * f k y))) ∣ ≤ (M * ρ)
      part₁ = ≤-trans (mvi-abs arch Dg M bd y (y + η) (mk∈ p≤y y≤q) (mk∈ p≤yη yη≤q))
                      (*-mono-≤ˡ 0≤M (≤-respˡ-≈ (sym absη) ηρ))

      R : A
      R = (f k (y + η) - f k y) - (f (suc k) y * ((y + η) - y))

      E : ∣ R ∣ ≤ (ε₁ * ρ)
      E = ≤-trans (IsDerivative.est Dk n′ y (y + η) (W∈ (mk∈ p≤y y≤q)) (W∈ (mk∈ p≤yη yη≤q))
                                      (≤-trans (≤-respˡ-≈ (sym absη′) ηρ) ρ≤ω₂))
                  (*-mono-≤ˡ (0≤1/[1+] n′) (≤-respˡ-≈ (sym absη) ηρ))

      part₂ : ∣ c * R ∣ ≤ (pow ρ k * (ε₁ * ρ))
      part₂ = ∣*∣≤ ∣c∣≤ρᵏ E

      T-eq : (((Δ[ k ] η (f 0) (y + η) + (- (c * f k (y + η)))) - (Δ[ k ] η (f 0) y + (- (c * f k y)))) + (c * R))
             ≈ (Δ[ suc k ] η (f 0) y - (pow η (suc k) * f (suc k) y))
      T-eq = solve 8 (λ A1 A0 c F1 F0 F′ η y →
               ((A1 :+ (:- (c :* F1))) :- (A0 :+ (:- (c :* F0)))) :+ c :* ((F1 :- F0) :- F′ :* ((y :+ η) :- y))
               := (A1 :- A0) :- (η :* c) :* F′)
               refl (Δ[ k ] η (f 0) (y + η)) (Δ[ k ] η (f 0) y) c (f k (y + η)) (f k y) (f (suc k) y) η y

      final-eq : ((M * ρ) + (pow ρ k * (ε₁ * ρ))) ≈ (1/[1+ n ] * pow ρ (suc k))
      final-eq = trans (solve 3 (λ ε P ρ → (ε :* P) :* ρ :+ P :* (ε :* ρ) := (ε :+ ε) :* (ρ :* P)) refl ε₁ (pow ρ k) ρ)
                       (*-cong (1/[1+]-half n) refl)

  est : ∀ k f → Chain l u k f → Est l u k f
  est zero    f ch n =
    0 , λ ρ η y 0≤ρ _ _ _ _ →
          ≈0⇒∣∣≤ (solve 1 (λ v → v :- con (+ 1) :* v := con (+ 0)) refl (f 0 y))
                 (0≤*0≤ (0≤1/[1+] n) (pow-nonneg 0 0≤ρ))
  est (suc k) f ch = est-step k f ch (est k (λ i → f (suc i)) (λ i i<k → ch (suc i) (s≤s i<k)))
