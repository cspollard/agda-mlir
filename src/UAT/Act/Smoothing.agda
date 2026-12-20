{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Smoothing a merely continuous activation (UAT.md, phase 7, step 7).
--
-- Replaces the plan's B-spline convolution by differences of
-- antiderivatives.  For σ uniformly continuous (on every interval) and
-- Δ[ k ] h σ x₀ # 0, let f 0, …, f k = σ be the tower of antiderivatives
-- on [ x₀ − E , x₀ + E ] (UAT.Act.Tower; E = 1 + k ∣ h ∣) and
--     g x = h⁻ᵏ · Δ[ k ] h (f 0) x .
--
--   (a) g has the chain of derivatives gᵢ = h⁻ᵏ Δ[ k ] h (f i) on
--       [ x₀ − 1 , x₀ + 1 ] (UAT.Act.DiffEst.Δ[]-derivative, scaled), with
--       g k x₀ = h⁻ᵏ Δ[ k ] h σ x₀ # 0: it is a SmoothNonPoly-style chain, so
--       UAT.Act.Smooth.mono-approx-shape gives a g-network within ε of tᵏ
--       on [−R, R], whose units' arguments stay in [ x₀ − 1 , x₀ + 1 ];
--   (b) g is within any ε of a shallow σ-network on that interval
--       (UAT.Act.SmoothApprox.approx-tower);
--   (c) substituting that σ-network for the activation of the g-network
--       (UAT.Act.Substitute) costs Σ ∣ output weights ∣ times ε, chosen after
--       the g-network.
--
--   h-apart            Δ[ k ] h σ x₀ # 0 and σ uniformly continuous give h # 0
--   smoothing-approx-pow   NonPoly σ gives ApproxPow σ  (σ respecting ≈,
--                      uniformly continuous on every interval; the field
--                      Archimedean and Cauchy complete)
--   smoothing-uat      ∀ d l u → Shallow-UAT σ d l u
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Smoothing
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Negation using (¬_)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤-≤; +-mono-≤ˡ; *-mono-≤-nonneg; -‿anti-≤; _⁻¹[_]; ⁻¹-#0; 0<⇒#0; 0≤+0≤; 0<+0<; x<y⇔0<y-x)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣*∣≤; ∣∣≤-resp-≈; ∣∣≤-intro; ∣∣≤-lower; ∣∣≤-upper; ∣∣≤⇔; ∣∣≤-nonneg; 0≤∣x∣; 0≤*0≤;
         *-mono-≤ˡ; ∣x*y∣≈∣x∣*∣y∣; 0<∣x∣⇒#0; ∣∣≤-mono)
open import Upstream.Field.Abs F L using (0≤⇒∣x∣≈x; #0⇒0<∣x∣; ≈0⇒∣∣≤)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F
  using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+]; small-modulus; IsCauchyComplete)
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; bound-ℕ; 0≤1/[1+]; 1/[1+]-half; 1/[1+]≤1)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Derivative.Base F L using (IsDerivative; _∈[_,_]; mk∈)
open import Data.Real.Abstract.Derivative.Rules F L using (derivative-const-*)

open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ)
open import UAT.Act.Base F L using (Fun; Cong; NonPoly; Δ[_]; Δ[]-+; Δ[]-const; Shallow-UAT)
open import UAT.Act.Diff F L using (pow; pow-cong; 2A; Δ[]-bound)
open import UAT.Act.DiffEst F L using (Chain; Δ[]-derivative)
open import UAT.Act.Ridge F L using (ApproxPow; pow-uat)
open import UAT.Act.Smooth F L using (mono-approx-shape)
open import UAT.Act.Substitute F L using (subst; subst-err; arg)
open import UAT.Act.Tower F L using (tower)
open import UAT.Act.SmoothApprox F L using (Gk; Gk-cong; approx-tower)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

#0-* : ∀ {x y} → x # 0# → y # 0# → (x * y) # 0#
#0-* {x} {y} p q = invertible⇒# {y = proj₁ (#⇒invertible p) * proj₁ (#⇒invertible q)}
  (trans (solve 4 (λ x y z w → (x :* y) :* (z :* w) := (x :* z) :* (y :* w)) refl x y (proj₁ (#⇒invertible p)) (proj₁ (#⇒invertible q)))
         (trans (*-cong (proj₂ (#⇒invertible p)) (proj₂ (#⇒invertible q))) (*-identityˡ 1#)))

pow-#0 : ∀ {x} → x # 0# → ∀ k → pow x k # 0#
pow-#0 p zero    = 0<⇒#0 0<1
pow-#0 p (suc k) = #0-* p (pow-#0 p k)

------------------------------------------------------------------------
-- h # 0

module _ (arch : IsArchimedean) (σ : Op₁ A) (cσ : Cong σ)
         (ucσ : ∀ l u → IsUniformlyContinuous l u σ) where

  h-apart : ∀ k′ x₀ h → Δ[ suc k′ ] h σ x₀ # 0# → h # 0#
  h-apart k′ x₀ h nz = 0<∣x∣⇒#0 (case-split (cotrans (0<1/[1+] (ω ⊗ k)) ∣ h ∣))
    where
    k = suc k′
    D = Δ[ k ] h σ x₀

    sm = small-modulus arch (#0⇒0<∣x∣ nz)
    K1 = proj₁ sm
    Λb = bound-ℕ arch (pow 2A k)
    Λ  = proj₁ Λb
    ε* = 1/[1+ K1 ⊗ Λ ]

    U : IsUniformlyContinuous (x₀ - 1#) (x₀ + 1#) σ
    U = ucσ (x₀ - 1#) (x₀ + 1#)

    ω : ℕ
    ω = IsUniformlyContinuous.ω U (K1 ⊗ Λ)

    θ : A
    θ = 1/[1+ ω ⊗ k ]

    -- the whole sum is below θ·k
    kθ : (fromℕ k * θ) ≤ 1/[1+ ω ]
    kθ = *1/[1+]-⊗≤ {c = fromℕ k} k ω ≤-refl

    ≤-addʳ : ∀ {x b} → 0# ≤ b → x ≤ (x + b)
    ≤-addʳ {x} {b} 0≤b = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤b)

    -- the k-th difference is small if h is
    contra : ∣ h ∣ < θ → ⊥
    contra q = bound lt
      where
      ph : ∣ h ∣ ≤ θ
      ph = <⇒≤ q

      x₀∈ : x₀ ∈[ x₀ - 1# , x₀ + 1# ]
      x₀∈ = mk∈ (≤-respʳ-≈ (trans (+-cong refl (solve 0 (:- con (+ 0) := con (+ 0)) refl)) (+-identityʳ x₀)) (+-mono-≤ˡ x₀ (-‿anti-≤ (<⇒≤ 0<1)))) (≤-respˡ-≈ (+-identityʳ x₀) (+-mono-≤ˡ x₀ (<⇒≤ 0<1)))

      jh-bd : ∀ j → j ℕ.< suc k → ∣ fromℕ j * h ∣ ≤ 1/[1+ ω ]
      jh-bd j j<k =
        ≤-trans {∣ fromℕ j * h ∣} {fromℕ k * θ} {1/[1+ ω ]}
          (≤-respˡ-≈ (sym (trans (∣x*y∣≈∣x∣*∣y∣ (fromℕ j) h) (*-cong (0≤⇒∣x∣≈x (0≤fromℕ j)) refl)))
             (≤-trans {fromℕ j * ∣ h ∣} {fromℕ k * ∣ h ∣} {fromℕ k * θ}
                (*-mono-≤-nonneg (0≤∣x∣ h) (fromℕ-mono-≤ (ℕP.≤-pred j<k)))
                (*-mono-≤ˡ (0≤fromℕ k) ph)))
          kθ

      pt∈ : ∀ j → j ℕ.< suc k → (x₀ + (fromℕ j * h)) ∈[ x₀ - 1# , x₀ + 1# ]
      pt∈ j j<k = mk∈ (+-mono-≤ˡ x₀ (≤-trans { - 1#} {fromℕ j * h} {fromℕ j * h} (proj₁ bds) ≤-refl))
                      (+-mono-≤ˡ x₀ (proj₂ bds))
        where
        bds = Equivalence.to ∣∣≤⇔ (≤-trans {∣ fromℕ j * h ∣} {1/[1+ ω ]} {1#} (jh-bd j j<k) (1/[1+]≤1 ω))

      E : A → A
      E y = σ y - σ x₀

      cE : Cong E
      cE e = +-cong (cσ e) refl

      bd : ∀ j → j ℕ.< suc k → ∣ E (x₀ + (fromℕ j * h)) ∣ ≤ ε*
      bd j j<k = IsUniformlyContinuous.est U (K1 ⊗ Λ) (x₀ + (fromℕ j * h)) x₀ (pt∈ j j<k) x₀∈
                   (∣∣≤-resp-≈ (solve 2 (λ x jh → jh := (x :+ jh) :- x) refl x₀ (fromℕ j * h)) (jh-bd j j<k))

      ΔE : ∣ Δ[ k ] h E x₀ ∣ ≤ (pow 2A k * ε*)
      ΔE = Δ[]-bound k h cE x₀ bd

      ΔE≈D : Δ[ k ] h E x₀ ≈ D
      ΔE≈D = trans (Δ[]-+ k h σ (λ _ → - σ x₀) x₀)
                   (trans (+-cong refl (Δ[]-const k′ h (- σ x₀) x₀)) (+-identityʳ D))

      bound : ¬ (1/[1+ K1 ] < ∣ D ∣)
      bound = ≤-trans {∣ D ∣} {pow 2A k * ε*} {1/[1+ K1 ]} (∣∣≤-resp-≈ ΔE≈D ΔE)
                (*1/[1+]-⊗≤ {c = pow 2A k} Λ K1 (proj₂ Λb))

      lt : 1/[1+ K1 ] < ∣ D ∣
      lt = ≤-<-trans {1/[1+ K1 ]} {1/[1+ K1 ] + 1/[1+ K1 ]} {∣ D ∣} (≤-addʳ (0≤1/[1+] K1)) (proj₂ sm)

    case-split : (0# < ∣ h ∣ ⊎ ∣ h ∣ < θ) → 0# < ∣ h ∣
    case-split (inj₁ p) = p
    case-split (inj₂ q) = ⊥-elim (contra q)

------------------------------------------------------------------------
-- The theorem

open import Upstream.Field.Properties F using (0<+0≤)
open import Upstream.Field.Abs F L using (∣-∣-tri)

module _ (arch : IsArchimedean) (CC : IsCauchyComplete) (σ : Op₁ A) (cσ : Cong σ)
         (ucσ : ∀ l u → IsUniformlyContinuous l u σ) where

  -- the monomial of degree k = suc k′ at the point x₀, step h
  module Mono (k′ : ℕ) (x₀ h : A) (nzD : Δ[ suc k′ ] h σ x₀ # 0#) (R n : ℕ) where
    k : ℕ
    k = suc k′

    hnz : h # 0#
    hnz = h-apart arch σ cσ ucσ k′ x₀ h nzD

    ρ s₀ E kρ : A
    ρ  = ∣ h ∣
    s₀ = 1/[1+ 0 ]
    kρ = fromℕ k * ρ
    E  = s₀ + kρ

    h⁻¹ : A
    h⁻¹ = h ⁻¹[ hnz ]

    l u : A
    l = x₀ - E
    u = x₀ + E

    0<E : 0# < E
    0<E = 0<+0≤ (0<1/[1+] 0) (0≤*0≤ (0≤fromℕ k) (0≤∣x∣ h))

    l<u : l < u
    l<u = Equivalence.from x<y⇔0<y-x
            (<-respʳ-≈ (solve 2 (λ x E → E :+ E := (x :+ E) :- (x :- E)) refl x₀ E) (0<+0< 0<E 0<E))

    T = tower arch CC σ cσ l<u (ucσ l u) k
    f : ℕ → Fun
    f = proj₁ T
    f≡ : f k ≡ σ
    f≡ = proj₁ (proj₂ T)
    ch : Chain l u k f
    ch = proj₁ (proj₂ (proj₂ T))
    cf : ∀ i → Cong (f i)
    cf = proj₁ (proj₂ (proj₂ (proj₂ T)))

    Gk′ : ℕ → Fun → Fun
    Gk′ = Gk arch σ cσ x₀ h hnz

    gf : ℕ → Fun
    gf i = Gk′ k (f i)

    g : Fun
    g = gf 0

    cg : Cong g
    cg = Gk-cong arch σ cσ x₀ h hnz k (cf 0)

    -- (a) the chain of g
    gf-deriv : Chain (x₀ - s₀) (x₀ + s₀) k gf
    gf-deriv i i<k =
      derivative-const-* (pow h⁻¹ k) (proj₁ (bound-ℕ arch ∣ pow h⁻¹ k ∣)) (proj₂ (bound-ℕ arch ∣ pow h⁻¹ k ∣))
        (Δ[]-derivative h ρ ≤-refl k (ch i i<k)
           (≤-reflexive (solve 3 (λ x s kρ → (x :- (s :+ kρ)) :+ kρ := x :- s) refl x₀ s₀ kρ))
           (≤-reflexive (solve 3 (λ x s kρ → (x :+ s) :+ kρ := x :+ (s :+ kρ)) refl x₀ s₀ kρ)))

    nz′ : gf k x₀ # 0#
    nz′ = ≡.subst (λ q → (pow h⁻¹ k * Δ[ k ] h q x₀) # 0#) (≡.sym f≡) (#0-* (pow-#0 (⁻¹-#0 hnz) k) nzD)

    n₁ : ℕ
    n₁ = n ⊗ 1

    -- the g-network, with its shape
    SH = mono-approx-shape arch g cg k′ x₀ 0 gf ≡.refl gf-deriv nz′ R n₁

    N : Shallow
    N = proj₁ SH

    within = proj₁ (proj₂ SH)
    range  = proj₁ (proj₂ (proj₂ SH))
    C      = proj₁ (proj₂ (proj₂ (proj₂ SH)))
    sumC   = proj₂ (proj₂ (proj₂ (proj₂ SH)))

    -- (b) g is approximated by σ-networks, after the g-network
    AT : Σ[ M ∈ Shallow ] (∀ x → x ∈[ x₀ - (E - kρ) , x₀ + (E - kρ) ] →
                            ∣ g x - ⟦ M ⟧ˢ 1 σ (λ _ → x) ∣ ≤ 1/[1+ n₁ ⊗ C ])
    AT = approx-tower arch σ cσ x₀ h hnz E k f f≡ ch cf (n₁ ⊗ C)

    M : Shallow
    M = proj₁ AT

    E-kρ≈s₀ : (E - kρ) ≈ s₀
    E-kρ≈s₀ = solve 2 (λ s kρ → (s :+ kρ) :- kρ := s) refl s₀ kρ

    in-ball : ∀ y → ∣ y - x₀ ∣ ≤ s₀ → y ∈[ x₀ - (E - kρ) , x₀ + (E - kρ) ]
    in-ball y d = mk∈ (≤-respˡ-≈ (+-cong refl (-‿cong (sym E-kρ≈s₀)))
                          (≤-respʳ-≈ (solve 2 (λ x y → x :+ (y :- x) := y) refl x₀ y)
                                     (+-mono-≤ˡ x₀ (proj₁ bds))))
                      (≤-respʳ-≈ (+-cong refl (sym E-kρ≈s₀))
                          (≤-respˡ-≈ (solve 2 (λ x y → x :+ (y :- x) := y) refl x₀ y) (+-mono-≤ˡ x₀ (proj₂ bds))))
      where bds = Equivalence.to ∣∣≤⇔ d

    result : Shallow
    result = subst M N

    approx : ∀ t → ∣ t ∣ ≤ fromℕ R → ∣ pow t k - ⟦ result ⟧ˢ 1 σ (λ _ → t) ∣ ≤ 1/[1+ n ]
    approx t ht =
      ≤-respʳ-≈ (1/[1+]-half n)
        (∣-∣-tri {a = 1/[1+ n₁ ]} {b = 1/[1+ n₁ ]} (within t ht)
           (≤-trans {_} {fromℕ C * 1/[1+ n₁ ⊗ C ]} {1/[1+ n₁ ]}
              (subst-err σ cσ g M N t (1/[1+ n₁ ⊗ C ]) (fromℕ C) (0≤1/[1+] (n₁ ⊗ C)) sumC
                 (λ j j<h → proj₂ AT (arg N t j) (in-ball (arg N t j) (range j j<h t ht))))
              (*1/[1+]-⊗≤ {c = fromℕ C} C n₁ ≤-refl)))

  smoothing-approx-pow : NonPoly σ → ApproxPow σ
  smoothing-approx-pow NP zero R n = one , λ t _ → ≈0⇒∣∣≤ (trans (+-cong refl (-‿cong (+-identityʳ 1#))) (-‿inverseʳ 1#))
                                                           (0≤1/[1+] n)
    where
    one : Shallow
    one = record { h = 0 ; w = λ _ _ → 0# ; b = λ _ → 0# ; c = λ _ → 0# ; c₀ = 1# }
  smoothing-approx-pow NP (suc k′) R n = go (NP (suc k′))
    where
    go : Σ[ x₀ ∈ A ] Σ[ h ∈ A ] (Δ[ suc k′ ] h σ x₀ # 0#) →
         Σ[ N ∈ Shallow ] (∀ t → ∣ t ∣ ≤ fromℕ R → ∣ pow t (suc k′) - ⟦ N ⟧ˢ 1 σ (λ _ → t) ∣ ≤ 1/[1+ n ])
    go (x₀ , h , nzD) = Mono.result k′ x₀ h nzD R n , Mono.approx k′ x₀ h nzD R n

  -- Shallow σ-networks are universal on every box.
  smoothing-uat : NonPoly σ → ∀ d l u → Shallow-UAT σ d l u
  smoothing-uat NP = pow-uat arch σ cσ (smoothing-approx-pow NP)
