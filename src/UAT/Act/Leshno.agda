{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Leshno, Lin, Pinkus and Schocken (UAT.md, phase 7, step 8), both
-- directions.  The converse: a σ whose shallow networks are universal
-- on [0, 1] is not a polynomial:
--
--   leshno-⇐   IsArchimedean → Shallow-UAT σ 1 0ᵖ 1ᵖ → NonPoly σ
--              (for σ respecting ≈)
--
-- and, for σ uniformly continuous on every interval, with the field
-- Cauchy complete (the antiderivatives of UAT.Act.Smoothing):
--
--   leshno-⇒   NonPoly σ → ∀ d l u → Shallow-UAT σ d l u
--   leshno     NonPoly σ ⇔ (∀ d l u → Shallow-UAT σ d l u)
--   leshno-1   NonPoly σ ⇔ Shallow-UAT σ 1 0ᵖ 1ᵖ
--
-- The converse is constructive.  Fix k.  The target xᵏ is within 1/[1+ n ] of a network
-- N on [0, 1], n chosen so that 2ᵏ/[1+ n ] ≤ ½ k!·hᵏ, h = 1/k.  The k-th
-- difference with step h at 0 of xᵏ is k!·hᵏ (UAT.Act.Diff), and that of
-- N − xᵏ is at most 2ᵏ/[1+ n ] (Δ[]-bound), so that of N is positive.
-- It is the sum over the units of cⱼ times the k-th difference of σ with
-- step wⱼ·h at bⱼ (net-diff: Δ is linear, and the difference of a
-- translate and a dilate is that of σ, Δ[]-translate and Δ[]-dilate).
-- A positive finite sum has a positive term (0<Σ⇒0<), and cⱼ·T > 0 gives
-- T # 0: this is the witness of NonPoly.  For k = 0 the witness for
-- k = 1 gives one by cotransitivity of #.
--
--   net, net-cong      a network as a function of one variable
--   unit-diff, net-diff   the differences of a unit and of a network
--   poly-case          Σ x₀ h. Δ[ suc k′ ] h σ x₀ # 0
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Leshno
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Bundles using (module Equivalence; _⇔_; mk⇔)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; *-mono-≤-nonneg; -‿anti-≤; +-reflects-≤; 0<*⇒#0ʳ; 0≤∧#0⇒0<; 0<⇒#0)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-resp-≈; ∣∣≤-intro; ∣∣≤-lower; ∣∣≤-upper; 0≤∣x∣; 0≤*0≤; *-mono-≤ˡ; ∣∣≤-mono; 0≤bound)
open import Upstream.Field.Properties F using (0<*0<)
open import Upstream.Series.Base F L using (0<Σ⇒0<)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-mono-≤; 0<fromℕ-suc)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+]; IsCauchyComplete)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; bound-ℕ; small-ℕ; 0≤1/[1+]; 1/[1+]-half)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<)

open import UAT.Base F L
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ)
open import UAT.Act.Base F L
  using (Shallow-UAT; Cong; NonPoly; Δ; Δ[_]; Δ[]-cong; Δ[]-resp; Δ[]-+; Δ[]-*; Δ[]-neg; Δ[]-const;
         Δ[]-translate; Δ[]-dilate)
open import UAT.Act.Diff F L
  using (pow; pow-cong; pw; pw-cong; fac; facA; Δ[]-pow-top; Δ[]-bound; Δ[]-Σ; pow-lip; pow-nonneg; 2A)
open import UAT.Act.RidgeSum F L using (inv-fac)
open import UAT.Act.Smoothing F L using (smoothing-uat)
open import UAT.Poly.Bernstein F L using (0ᵖ; 1ᵖ)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

module _ (σ : Op₁ A) (cσ : Cong σ) where

  -- a network as a function of one variable
  net : Shallow → A → A
  net N y = ⟦ N ⟧ˢ 1 σ (λ _ → y)

  net-cong : ∀ N → Cong (net N)
  net-cong N e = +-cong refl
    (Σ-cong< (Shallow.h N) (λ j _ → *-cong refl (cσ (+-cong (+-cong refl (*-cong refl e)) refl))))

  -- The k-th difference of one hidden unit is a k-th difference of σ,
  -- with the step scaled by the weight and the point shifted by the bias.
  unit-diff : ∀ k h (N : Shallow) j →
    Δ[ suc k ] h (λ y → Shallow.c N j * σ ((Σ[< 1 ] λ i → Shallow.w N j i * y) + Shallow.b N j)) 0#
    ≈ (Shallow.c N j * Δ[ suc k ] (Shallow.w N j 0 * h) σ (Shallow.b N j))
  unit-diff k h N j =
    trans (Δ[]-* (suc k) h c u 0#)
    (*-cong refl
      (trans (Δ[]-cong (suc k) h {g = λ y → g (wj * y)} (λ y → cσ (unit≈ y)) 0#)
      (trans (Δ[]-dilate (suc k) h wj {g} cg 0#)
      (trans (Δ[]-translate (suc k) (wj * h) bj {σ} cσ (wj * 0#))
             (Δ[]-resp (suc k) (wj * h) cσ (trans (+-cong refl (zeroʳ wj)) (+-identityʳ bj)))))))
    where
    c  = Shallow.c N j
    wj = Shallow.w N j 0
    bj = Shallow.b N j
    u : A → A
    u y = σ ((Σ[< 1 ] λ i → Shallow.w N j i * y) + bj)
    g : A → A
    g t = σ (bj + t)
    cg : Cong g
    cg e = cσ (+-cong refl e)
    unit≈ : ∀ y → ((Σ[< 1 ] λ i → Shallow.w N j i * y) + bj) ≈ (bj + (wj * y))
    unit≈ y = solve 3 (λ w y b → (con (+ 0) :+ w :* y) :+ b := b :+ w :* y) refl wj y bj

  -- Δ of a network is the sum of the differences of its units.
  net-diff : ∀ k h N →
    Δ[ suc k ] h (net N) 0# ≈ (Σ[< Shallow.h N ] λ j → Shallow.c N j * Δ[ suc k ] (Shallow.w N j 0 * h) σ (Shallow.b N j))
  net-diff k h N =
    trans (Δ[]-+ (suc k) h (λ _ → Shallow.c₀ N) S 0#)
    (trans (+-cong (Δ[]-const k h (Shallow.c₀ N) 0#) (Δ[]-Σ k h (Shallow.h N) gj 0#))
    (trans (+-identityˡ _)
           (Σ-cong< (Shallow.h N) (λ j _ → unit-diff k h N j))))
    where
    gj : ℕ → A → A
    gj j y = Shallow.c N j * σ ((Σ[< 1 ] λ i → Shallow.w N j i * y) + Shallow.b N j)
    S : A → A
    S y = Σ[< Shallow.h N ] λ j → gj j y

  ----------------------------------------------------------------------
  -- Universal on [0, 1] implies not a polynomial

  module _ (arch : IsArchimedean) (U : Shallow-UAT σ 1 0ᵖ 1ᵖ) where

    pow1 : ∀ k → pow 1# k ≈ 1#
    pow1 zero    = refl
    pow1 (suc k) = trans (*-cong refl (pow1 k)) (*-identityˡ 1#)

    pow-pos : ∀ k {x} → 0# < x → 0# < pow x k
    pow-pos zero    p = 0<1
    pow-pos (suc k) p = 0<*0< p (pow-pos k p)

    abs1 : ∀ {t} → t ∈[ 0# , 1# ] → ∣ t ∣ ≤ 1#
    abs1 (mk∈ lo hi) =
      ∣∣≤-intro hi (≤-trans (≤-respʳ-≈ (solve 0 (:- con (+ 0) := con (+ 0)) refl) (-‿anti-≤ lo)) (<⇒≤ 0<1))

    poly-case : ∀ k′ → Σ[ x₀ ∈ A ] Σ[ h ∈ A ] (Δ[ suc k′ ] h σ x₀ # 0#)
    poly-case k′ = Shallow.b N j , Shallow.w N j 0 * h₀ , T#0
      where
      k  = suc k′
      h₀ = 1/[1+ k′ ]

      f : Point → A
      f y = pow (y 0) k

      Kk = fromℕ k * pow 1# k

      uc : IsUniformlyContinuousᴮ 1 0ᵖ 1ᵖ f
      uc = record { ω = λ n → n ⊗ k ; est = est }
        where
        Kk≤k : Kk ≤ fromℕ k
        Kk≤k = ≤-respˡ-≈ (sym (trans (*-cong refl (pow1 k)) (*-identityʳ _))) ≤-refl
        est : ∀ n y y′ → _∈ᴮ[_,_] {1} y 0ᵖ 1ᵖ → _∈ᴮ[_,_] {1} y′ 0ᵖ 1ᵖ →
              Close 1 1/[1+ n ⊗ k ] y y′ → ∣ f y - f y′ ∣ ≤ 1/[1+ n ]
        est n y y′ y∈ y′∈ cl =
          ≤-trans (pow-lip k {R = 1#} ≤-refl (abs1 (y∈ 0 (s≤s ℕ.z≤n))) (abs1 (y′∈ 0 (s≤s ℕ.z≤n))))
          (≤-trans (*-mono-≤ˡ (0≤*0≤ (0≤fromℕ k) (pow-nonneg k (<⇒≤ 0<1))) (cl 0 (s≤s ℕ.z≤n)))
                   (*1/[1+]-⊗≤ {c = Kk} k n Kk≤k))

      V   = facA k * pow h₀ k
      0<V : 0# < V
      0<V = 0<*0< (0≤∧#0⇒0< (0≤fromℕ (fac k)) (invertible⇒# (proj₂ (inv-fac k)))) (pow-pos k (0<1/[1+] k′))

      h2 = 1/[1+ 0 ⊗ 1 ]
      h2h2 : (h2 + h2) ≈ 1#
      h2h2 = trans (1/[1+]-half 0)
                   (trans (sym (solve 1 (λ x → (con (+ 1) :+ con (+ 0)) :* x := x) refl (1/[1+ 0 ])))
                          (1/[1+]-inverse 0))
      c   = V * h2
      0<c : 0# < c
      0<c = 0<*0< 0<V (0<1/[1+] (0 ⊗ 1))
      V≈ : V ≈ (c + c)
      V≈ = trans (sym (*-identityʳ V)) (trans (*-cong refl (sym h2h2)) (distribˡ V h2 h2))

      K  = proj₁ (small-ℕ arch 0<c)
      Λ  = proj₁ (bound-ℕ arch (pow 2A k))
      n  = K ⊗ Λ
      ε  = 1/[1+ n ]
      N  = proj₁ (U f uc n)
      wt = proj₂ (U f uc n)

      ε≤c : (pow 2A k * ε) ≤ c
      ε≤c = ≤-trans (*1/[1+]-⊗≤ {c = pow 2A k} Λ K (proj₂ (bound-ℕ arch (pow 2A k)))) (proj₂ (small-ℕ arch 0<c))

      E : A → A
      E y = pow y k - net N y

      cE : Cong E
      cE e = +-cong (pow-cong k e) (-‿cong (net-cong N e))

      point∈ : ∀ j → j ℕ.< suc k → (0# + (fromℕ j * h₀)) ∈[ 0# , 1# ]
      point∈ j j<k = mk∈ (≤-respʳ-≈ (sym (+-identityˡ _)) (0≤*0≤ (0≤fromℕ j) (0≤1/[1+] k′)))
                         (≤-respˡ-≈ (sym (+-identityˡ _))
                            (≤-respʳ-≈ (1/[1+]-inverse k′)
                               (*-mono-≤-nonneg (0≤1/[1+] k′) (fromℕ-mono-≤ (ℕP.≤-pred j<k)))))

      bd : ∀ j → j ℕ.< suc k → ∣ E (0# + (fromℕ j * h₀)) ∣ ≤ ε
      bd j j<k = wt (λ _ → 0# + (fromℕ j * h₀)) (λ i _ → point∈ j j<k)

      ΔE : ∣ Δ[ k ] h₀ E 0# ∣ ≤ (pow 2A k * ε)
      ΔE = Δ[]-bound k h₀ cE 0# bd

      ΔE≈ : Δ[ k ] h₀ E 0# ≈ (V - Δ[ k ] h₀ (net N) 0#)
      ΔE≈ = trans (Δ[]-+ k h₀ (pw k) (λ y → - net N y) 0#)
                  (+-cong (Δ[]-pow-top k h₀ 0#) (Δ[]-neg k h₀ (net N) 0#))

      D = Δ[ k ] h₀ (net N) 0#

      v1 : (V - D) ≤ c
      v1 = ≤-trans (∣∣≤-lower (∣∣≤-resp-≈ ΔE≈ ΔE)) ε≤c

      c≤D : c ≤ D
      c≤D = +-reflects-≤ c
              (≤-respʳ-≈ (+-comm c D)
                (≤-respˡ-≈ V≈
                  (≤-respˡ-≈ (solve 2 (λ v d → (v :- d) :+ d := v) refl V D) (+-mono-≤ D v1))))

      0<D : 0# < D
      0<D = <-≤-trans 0<c c≤D

      jw = 0<Σ⇒0< _ (Shallow.h N) (<-respʳ-≈ (net-diff k′ h₀ N) 0<D)
      j  = proj₁ jw
      T#0 : Δ[ suc k′ ] (Shallow.w N j 0 * h₀) σ (Shallow.b N j) # 0#
      T#0 = 0<*⇒#0ʳ (proj₂ (proj₂ jw))

    leshno-⇐ : NonPoly σ
    leshno-⇐ (suc k′) = poly-case k′
    leshno-⇐ zero     = go (poly-case 0)
      where
      go : Σ[ x₀ ∈ A ] Σ[ h ∈ A ] (Δ[ 1 ] h σ x₀ # 0#) → Σ[ x₀ ∈ A ] Σ[ h ∈ A ] (Δ[ 0 ] h σ x₀ # 0#)
      go (x₀ , h , p) =
        [ (λ q → x₀ + h , 0# , q) , (λ q → x₀ , 0# , #-sym q) ]′
          (#-cotrans (Equivalence.from #⇔-#0 p) 0#)

------------------------------------------------------------------------
-- The forward direction, and the equivalence (step 7 gives it)

module _ (arch : IsArchimedean) (CC : IsCauchyComplete) (σ : Op₁ A) (cσ : Cong σ)
         (ucσ : ∀ l u → IsUniformlyContinuous l u σ) where

  -- A continuous σ that is not a polynomial gives universal shallow
  -- networks on every box, in every dimension.
  leshno-⇒ : NonPoly σ → ∀ d l u → Shallow-UAT σ d l u
  leshno-⇒ = smoothing-uat arch CC σ cσ ucσ

  -- Leshno, Lin, Pinkus and Schocken: for σ uniformly continuous on every
  -- interval, σ is not a polynomial (NonPoly) if and only if shallow
  -- σ-networks are universal, in one dimension on [0, 1] or in every
  -- dimension on every box.
  leshno : NonPoly σ ⇔ (∀ d l u → Shallow-UAT σ d l u)
  leshno = mk⇔ leshno-⇒ (λ U → leshno-⇐ σ cσ arch (U 1 0ᵖ 1ᵖ))

  leshno-1 : NonPoly σ ⇔ Shallow-UAT σ 1 0ᵖ 1ᵖ
  leshno-1 = mk⇔ (λ NP → leshno-⇒ NP 1 0ᵖ 1ᵖ) (leshno-⇐ σ cσ arch)
