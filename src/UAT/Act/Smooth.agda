{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Smooth activations (UAT.md, phase 7, step 6): sin, exp, the Gaussian
-- and every other activation that has enough derivatives, and that is
-- neither ReLU-like nor sigmoidal, give universal shallow networks in
-- every dimension.
--
--   SmoothNonPoly σ    for every k there are a point b, a radius
--                      1/[1+ r ], and a chain σ = f 0, f 1, …, f k of
--                      derivatives on [ b − 1/[1+ r ] , b + 1/[1+ r ] ]
--                      (agda-reals' IsDerivative, UAT.Act.DiffEst.Chain)
--                      with f k b # 0: "σ is not a polynomial", in the
--                      form the proof uses
--   smooth-nonpoly-∞   the case of an activation with derivatives of all
--                      orders on every interval and one point b where none
--                      of them vanishes
--
-- For σ respecting ≈ (Cong):
--
--   mono-approx        every monomial tᵏ is approximated on [−R, R] by a
--                      shallow σ-network with k + 1 units (k = 0: the
--                      output bias)
--   mono-approx-shape  the same network, with its shape: its units' arguments
--                      stay within 1/[1+ r ] of b for ∣ t ∣ ≤ R, and its output
--                      weights have ℓ¹ norm at most a natural number (so
--                      UAT.Act.Smoothing can replace the activation)
--   smooth-approx-pow  ApproxPow σ
--   smooth-uat         ∀ d l u → Shallow-UAT σ d l u
--
-- The network of mono-approx is the k-th difference in the weight,
--     t ↦ q · Σⱼ Sg k j · σ (j δ t + b) ,   q = (δᵏ f k b)⁻¹ ,
-- that is q · Δ[ k ] (δ t) σ b (UAT.Act.Diff.Δ[]-expand), and
-- UAT.Act.DiffEst.est says it is within ε (δR)ᵏ of (δ t)ᵏ f k b on
-- ∣ t ∣ ≤ R, for δ small enough that the ball of radius k δ R around b
-- lies in the interval.  Then q Δ is within ε Rᵏ/∣ f k b ∣ of tᵏ.  The
-- numbers are chosen backwards: ε from n, R, k and a natural bound for
-- 1/∣ f k b ∣ (small-ℕ, from f k b # 0); δ = 1/[1+ J ] from ε's modulus
-- and the radius, with δᵏ·(1 + J)ᵏ = 1 so that q's size is explicit.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Smooth
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤-≤; +-mono-≤ˡ; *-mono-≤-nonneg; _⁻¹[_]; ⁻¹-inverse; ⁻¹-inverseˡ)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣*∣≤; ∣∣≤-resp-≈; ∣∣≤-nonneg; 0≤∣x∣; 0≤*0≤; *-mono-≤ˡ; ∣x*y∣≈∣x∣*∣y∣; ∣x-y∣≈∣y-x∣; ∣∣-cong;
         ≤⇒0≤-; 0≤-⇒≤)
open import Upstream.Field.Abs F L using (≈0⇒∣∣≤; 0≤⇒∣x∣≈x; #0⇒0<∣x∣)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong; Σ-*ˡ; Σ-nonneg)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; bound-ℕ; small-ℕ; 0≤1/[1+]; fromℕ-*; shrink-ˡ; shrink-ʳ)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)

open import UAT.Base F L using (Point)
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ)
open import UAT.Act.Base F L using (Fun; Cong; Δ[_]; Shallow-UAT)
open import UAT.Act.Diff F L using (pow; Sg; Δ[]-expand; pow-nonneg; Sg-abs; 2A)
open import UAT.Act.Substitute F L using (arg)
open import UAT.Act.DiffEst F L using (Chain; Est; est)
open import UAT.Act.Ridge F L using (ApproxPow; pow-uat)
open import Data.Real.Abstract.Derivative.Base F L using (IsDerivative)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The hypothesis

SmoothNonPoly : Op₁ A → Set _
SmoothNonPoly σ = ∀ k → Σ[ b ∈ A ] Σ[ r ∈ ℕ ] Σ[ f ∈ (ℕ → Fun) ]
  ((f 0 ≡ σ) × Chain (b - 1/[1+ r ]) (b + 1/[1+ r ]) k f × (f k b # 0#))

-- Derivatives of all orders on every interval, none vanishing at b.
smooth-nonpoly-∞ : ∀ {σ} (f : ℕ → Fun) (b : A) → f 0 ≡ σ →
                   (∀ i l u → IsDerivative l u (f i) (f (suc i))) →
                   (∀ k → f k b # 0#) → SmoothNonPoly σ
smooth-nonpoly-∞ f b e D nz k = b , 0 , f , e , (λ i _ → D i _ _) , nz k

------------------------------------------------------------------------
-- Small lemmas

private
  -- δ · s = 1 gives δᵏ · sᵏ = 1
  pow-inv : ∀ k {x y} → (x * y) ≈ 1# → (pow x k * pow y k) ≈ 1#
  pow-inv zero    e = *-identityˡ 1#
  pow-inv (suc k) {x} {y} e =
    trans (solve 4 (λ x y X Y → (x :* X) :* (y :* Y) := (x :* y) :* (X :* Y)) refl x y (pow x k) (pow y k))
          (trans (*-cong e (pow-inv k e)) (*-identityˡ 1#))

  pow-* : ∀ k x y → pow (x * y) k ≈ (pow x k * pow y k)
  pow-* zero    x y = sym (*-identityˡ 1#)
  pow-* (suc k) x y =
    trans (*-cong refl (pow-* k x y))
          (solve 4 (λ x y X Y → (x :* y) :* (X :* Y) := (x :* X) :* (y :* Y)) refl x y (pow x k) (pow y k))

  -- 1/[1+ K ] ≤ ∣ x ∣ bounds the inverse by 1 + K
  inv-bound : ∀ {x} (nz : x # 0#) K → 1/[1+ K ] ≤ ∣ x ∣ → ∣ x ⁻¹[ nz ] ∣ ≤ fromℕ (suc K)
  inv-bound {x} nz K lb =
    ≤-trans (≤-reflexive (trans (sym (*-identityˡ ∣ y ∣)) (trans (*-cong (sym se) refl) (*-assoc s e ∣ y ∣))))
    (≤-trans (*-mono-≤ˡ (0≤fromℕ (suc K)) (*-mono-≤-nonneg (0≤∣x∣ y) lb))
             (≤-reflexive (trans (*-cong refl xy) (*-identityʳ s))))
    where
    y = x ⁻¹[ nz ]
    s = fromℕ (suc K)
    e = 1/[1+ K ]

    se : (s * e) ≈ 1#
    se = 1/[1+]-inverse K

    xy : (∣ x ∣ * ∣ y ∣) ≈ 1#
    xy = trans (sym (∣x*y∣≈∣x∣*∣y∣ x y)) (trans (∣∣-cong (⁻¹-inverse nz)) (0≤⇒∣x∣≈x (<⇒≤ 0<1)))

------------------------------------------------------------------------
-- The network

module _ (σ : Op₁ A) (cσ : Cong σ) where

  mono-net : ℕ → A → A → A → Shallow
  mono-net k b δ q = record
    { h = suc k ; w = λ j _ → fromℕ j * δ ; b = λ _ → b ; c = λ j → q * Sg k j ; c₀ = 0# }

  ⟦mono-net⟧ : ∀ k b δ q t →
               ⟦ mono-net k b δ q ⟧ˢ 1 σ (λ _ → t) ≈ (q * Δ[ k ] (δ * t) σ b)
  ⟦mono-net⟧ k b δ q t =
    trans (+-identityˡ _)
    (trans (Σ-cong (suc k) term)
    (trans (Σ-*ˡ q (λ j → Sg k j * σ (b + (fromℕ j * (δ * t)))) (suc k))
           (*-cong refl (sym (Δ[]-expand k (δ * t) cσ b)))))
    where
    term : ∀ j → ((q * Sg k j) * σ ((Σ[< 1 ] λ i → (fromℕ j * δ) * t) + b))
                 ≈ (q * (Sg k j * σ (b + (fromℕ j * (δ * t)))))
    term j = trans (*-assoc q (Sg k j) _)
                   (*-cong refl (*-cong refl
                     (cσ (solve 4 (λ J δ t b → (con (+ 0) :+ (J :* δ) :* t) :+ b := b :+ J :* (δ :* t)) refl
                                  (fromℕ j) δ t b))))

------------------------------------------------------------------------
-- Monomials

module _ (arch : IsArchimedean) (σ : Op₁ A) (cσ : Cong σ) where

  -- The network with its shape: every unit's argument stays in the ball of
  -- radius 1/[1+ r ] around b while ∣ t ∣ ≤ R (so that a σ-network for the
  -- activation, good on that ball, can replace the units: UAT.Act.Substitute),
  -- and the output weights have ℓ¹ norm at most a natural number.
  mono-approx-shape : ∀ k′ b r (f : ℕ → Fun) → f 0 ≡ σ →
                Chain (b - 1/[1+ r ]) (b + 1/[1+ r ]) (suc k′) f → f (suc k′) b # 0# →
                ∀ R n → Σ[ N ∈ Shallow ]
                  ((∀ t → ∣ t ∣ ≤ fromℕ R → ∣ pow t (suc k′) - ⟦ N ⟧ˢ 1 σ (λ _ → t) ∣ ≤ 1/[1+ n ])
                  × (∀ j → j ℕ.< Shallow.h N → ∀ t → ∣ t ∣ ≤ fromℕ R → ∣ arg N t j - b ∣ ≤ 1/[1+ r ])
                  × Σ[ C ∈ ℕ ] ((Σ[< Shallow.h N ] λ j → ∣ Shallow.c N j ∣) ≤ fromℕ C))
  mono-approx-shape k′ b r f f0 ch nz R n = mono-net σ cσ k b δ q , within , range , C₁ , sumC
    where
    k = suc k′
    s₀ = 1/[1+ r ]
    κ = f k b

    -- a natural bound for 1 / ∣ κ ∣
    Kκ = proj₁ (small-ℕ arch (#0⇒0<∣x∣ nz))
    sK = fromℕ (suc Kκ)
    κ⁻¹ = κ ⁻¹[ nz ]

    Rn = fromℕ R
    Cq = sK * pow Rn k
    Q  = proj₁ (bound-ℕ arch Cq)

    -- the estimate, with ε = 1/[1+ n ⊗ Q ]
    E = est arch k f ch (n ⊗ Q)
    m = proj₁ E

    μ  = r ℕ.+ m
    NK = k ℕ.* R
    J  = μ ⊗ NK
    δ  = 1/[1+ J ]
    s  = fromℕ (suc J)
    Λ  = pow s k
    q  = Λ * κ⁻¹
    ρ  = δ * Rn

    0≤δ : 0# ≤ δ
    0≤δ = 0≤1/[1+] J

    0≤ρ : 0# ≤ ρ
    0≤ρ = 0≤*0≤ 0≤δ (0≤fromℕ R)

    δs : (δ * s) ≈ 1#
    δs = trans (*-comm δ s) (1/[1+]-inverse J)

    Λδ : (Λ * pow δ k) ≈ 1#
    Λδ = trans (*-comm Λ (pow δ k)) (pow-inv k δs)

    0≤Λ : 0# ≤ Λ
    0≤Λ = pow-nonneg k (0≤fromℕ (suc J))

    -- the ball of radius k ρ
    kρ : A
    kρ = fromℕ k * ρ

    kρ≈ : kρ ≈ (fromℕ NK * δ)
    kρ≈ = trans (solve 3 (λ K δ R → K :* (δ :* R) := (K :* R) :* δ) refl (fromℕ k) δ Rn)
                (*-cong (sym (fromℕ-* k R)) refl)

    kρ≤μ : kρ ≤ 1/[1+ μ ]
    kρ≤μ = ≤-respˡ-≈ (sym kρ≈) (*1/[1+]-⊗≤ {c = fromℕ NK} NK μ ≤-refl)

    kρ≤s₀ : kρ ≤ s₀
    kρ≤s₀ = shrink-ˡ r m kρ≤μ

    ρ≤kρ : ρ ≤ kρ
    ρ≤kρ = ≤-respʳ-≈ (sym kρ≈)
             (≤-respˡ-≈ (*-comm Rn δ)
               (*-mono-≤-nonneg 0≤δ (fromℕ-mono-≤ (ℕP.m≤m+n R (k′ ℕ.* R)))))

    ρ≤m : ρ ≤ 1/[1+ m ]
    ρ≤m = ≤-trans ρ≤kρ (shrink-ʳ r m kρ≤μ)

    lo : ((b - s₀) + kρ) ≤ b
    lo = 0≤-⇒≤ {(b - s₀) + kρ} {b}
           (≤-respʳ-≈ (solve 3 (λ b s k → s :- k := b :- ((b :- s) :+ k)) refl b s₀ kρ) (≤⇒0≤- kρ≤s₀))

    hi : (b + kρ) ≤ (b + s₀)
    hi = +-mono-≤ˡ b kρ≤s₀

    within : ∀ t → ∣ t ∣ ≤ Rn → ∣ pow t k - ⟦ mono-net σ cσ k b δ q ⟧ˢ 1 σ (λ _ → t) ∣ ≤ 1/[1+ n ]
    within t ht =
      ≤-trans (∣∣≤-resp-≈ key (∣*∣≤ {x = q} {y = P - D} {a = Λ * sK} {b = 1/[1+ n ⊗ Q ] * pow ρ k} q-bound PD-bound))
              (≤-trans (≤-reflexive eqF) (*1/[1+]-⊗≤ {c = Cq} Q n (proj₂ (bound-ℕ arch Cq))))
      where
      η = δ * t
      D = Δ[ k ] η σ b
      P = pow η k * κ

      ∣η∣≤ρ : ∣ η ∣ ≤ ρ
      ∣η∣≤ρ = ≤-respˡ-≈ (sym (trans (∣x*y∣≈∣x∣*∣y∣ δ t) (*-cong (0≤⇒∣x∣≈x 0≤δ) refl)))
                        (*-mono-≤ˡ 0≤δ ht)

      Eσ : ∣ D - P ∣ ≤ (1/[1+ n ⊗ Q ] * pow ρ k)
      Eσ = ≡.subst (λ g → ∣ Δ[ k ] η g b - (pow η k * f k b) ∣ ≤ (1/[1+ n ⊗ Q ] * pow ρ k)) f0
                   (proj₂ E ρ η b 0≤ρ ρ≤m ∣η∣≤ρ lo hi)

      PD-bound : ∣ P - D ∣ ≤ (1/[1+ n ⊗ Q ] * pow ρ k)
      PD-bound = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ D P) Eσ

      q-bound : ∣ q ∣ ≤ (Λ * sK)
      q-bound = ∣*∣≤ {x = Λ} {y = κ⁻¹} {a = Λ} {b = sK} (∣∣≤-nonneg 0≤Λ)
                     (inv-bound nz Kκ (proj₂ (small-ℕ arch (#0⇒0<∣x∣ nz))))

      -- q · P = tᵏ: Λ δᵏ = 1 and κ κ⁻¹ = 1
      qP : (q * P) ≈ pow t k
      qP = trans (*-cong refl (*-cong (pow-* k δ t) refl))
           (trans (solve 5 (λ Λ κ⁻¹ Pδ Pt κ → (Λ :* κ⁻¹) :* ((Pδ :* Pt) :* κ) := (Λ :* Pδ) :* ((κ :* κ⁻¹) :* Pt))
                         refl Λ κ⁻¹ (pow δ k) (pow t k) κ)
           (trans (*-cong Λδ (*-cong (⁻¹-inverse nz) refl))
                  (trans (*-cong refl (*-identityˡ (pow t k))) (*-identityˡ (pow t k)))))

      key : (q * (P - D)) ≈ (pow t k - ⟦ mono-net σ cσ k b δ q ⟧ˢ 1 σ (λ _ → t))
      key = trans (solve 3 (λ q P D → q :* (P :- D) := q :* P :- q :* D) refl q P D)
                  (+-cong qP (-‿cong (sym (⟦mono-net⟧ σ cσ k b δ q t))))

      eqF : ((Λ * sK) * (1/[1+ n ⊗ Q ] * pow ρ k)) ≈ (Cq * 1/[1+ n ⊗ Q ])
      eqF = trans (*-cong refl (*-cong refl (pow-* k δ Rn)))
            (trans (solve 5 (λ Λ sK ε Pδ PR → (Λ :* sK) :* (ε :* (Pδ :* PR)) := (Λ :* Pδ) :* ((sK :* PR) :* ε))
                            refl Λ sK 1/[1+ n ⊗ Q ] (pow δ k) (pow Rn k))
                   (trans (*-cong Λδ refl) (*-identityˡ _)))

    -- the units' arguments stay in the ball
    range : ∀ j → j ℕ.< suc k → ∀ t → ∣ t ∣ ≤ Rn → ∣ arg (mono-net σ cσ k b δ q) t j - b ∣ ≤ s₀
    range j j<k t ht =
      ≤-trans (∣∣≤-resp-≈ (sym e₁) (∣*∣≤ {x = fromℕ j * δ} {y = t} {a = fromℕ k * δ} {b = Rn}
                                         (≤-trans (∣∣≤-nonneg (0≤*0≤ (0≤fromℕ j) 0≤δ)) jδ≤kδ) ht))
              (≤-trans (≤-reflexive (solve 3 (λ k δ R → (k :* δ) :* R := k :* (δ :* R)) refl (fromℕ k) δ Rn)) kρ≤s₀)
      where
      e₁ : (((Σ[< 1 ] λ i → (fromℕ j * δ) * t) + b) - b) ≈ ((fromℕ j * δ) * t)
      e₁ = solve 4 (λ j δ t b → (con (+ 0) :+ (j :* δ) :* t) :+ b :- b := (j :* δ) :* t) refl (fromℕ j) δ t b

      jδ≤kδ : (fromℕ j * δ) ≤ (fromℕ k * δ)
      jδ≤kδ = *-mono-≤-nonneg 0≤δ (fromℕ-mono-≤ (ℕP.≤-pred j<k))

    -- the output weights have ℓ¹ norm at most a natural number
    q-bound′ : ∣ q ∣ ≤ (Λ * sK)
    q-bound′ = ∣*∣≤ {x = Λ} {y = κ⁻¹} {a = Λ} {b = sK} (∣∣≤-nonneg 0≤Λ)
                    (inv-bound nz Kκ (proj₂ (small-ℕ arch (#0⇒0<∣x∣ nz))))

    Cb : A
    Cb = (Λ * sK) * pow 2A k

    C₁ : ℕ
    C₁ = proj₁ (bound-ℕ arch Cb)

    sumC : (Σ[< suc k ] λ j → ∣ q * Sg k j ∣) ≤ fromℕ C₁
    sumC = ≤-trans (≤-reflexive (trans (Σ-cong (suc k) (λ j → ∣x*y∣≈∣x∣*∣y∣ q (Sg k j)))
                                       (Σ-*ˡ ∣ q ∣ (λ j → ∣ Sg k j ∣) (suc k))))
           (≤-trans (*-mono-≤-nonneg (Σ-nonneg {λ j → ∣ Sg k j ∣} (suc k) (λ j → 0≤∣x∣ (Sg k j))) q-bound′)
           (≤-trans (*-mono-≤ˡ (0≤*0≤ 0≤Λ (0≤fromℕ (suc Kκ))) (Sg-abs k))
                    (proj₂ (bound-ℕ arch Cb))))

  mono-approx : ∀ k′ b r (f : ℕ → Fun) → f 0 ≡ σ →
                Chain (b - 1/[1+ r ]) (b + 1/[1+ r ]) (suc k′) f → f (suc k′) b # 0# →
                ∀ R n → Σ[ N ∈ Shallow ]
                  (∀ t → ∣ t ∣ ≤ fromℕ R → ∣ pow t (suc k′) - ⟦ N ⟧ˢ 1 σ (λ _ → t) ∣ ≤ 1/[1+ n ])
  mono-approx k′ b r f f0 ch nz R n =
    let sh = mono-approx-shape k′ b r f f0 ch nz R n in proj₁ sh , proj₁ (proj₂ sh)

------------------------------------------------------------------------
-- Universality

module _ (arch : IsArchimedean) (σ : Op₁ A) (cσ : Cong σ) where

  smooth-approx-pow : SmoothNonPoly σ → ApproxPow σ
  smooth-approx-pow S zero R n = one , λ t _ → ≈0⇒∣∣≤ (trans (+-cong refl (-‿cong (+-identityʳ 1#))) (-‿inverseʳ 1#))
                                                       (0≤1/[1+] n)
    where
    one : Shallow
    one = record { h = 0 ; w = λ _ _ → 0# ; b = λ _ → 0# ; c = λ _ → 0# ; c₀ = 1# }
  smooth-approx-pow S (suc k′) R n = from (S (suc k′))
    where
    from : (Σ[ b ∈ A ] Σ[ r ∈ ℕ ] Σ[ f ∈ (ℕ → Fun) ]
             ((f 0 ≡ σ) × Chain (b - 1/[1+ r ]) (b + 1/[1+ r ]) (suc k′) f × (f (suc k′) b # 0#))) →
           Σ[ N ∈ Shallow ] (∀ t → ∣ t ∣ ≤ fromℕ R → ∣ pow t (suc k′) - ⟦ N ⟧ˢ 1 σ (λ _ → t) ∣ ≤ 1/[1+ n ])
    from (b , r , f , f0 , ch , nz) = mono-approx arch σ cσ k′ b r f f0 ch nz R n

  -- Shallow σ-networks are universal on every box.
  smooth-uat : SmoothNonPoly σ → ∀ d l u → Shallow-UAT σ d l u
  smooth-uat S = pow-uat arch σ cσ (smooth-approx-pow S)
