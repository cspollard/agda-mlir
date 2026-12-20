{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Smoothing by differences of antiderivatives (UAT.md, phase 7, step 7),
-- part (b): the smoothed activation is approximated by σ-networks.
--
-- Fix x₀, a step h # 0 and a radius E.  For a function g put
--     Gk k g x = h⁻ᵏ · Δ[ k ] h g x .
-- For a tower f 0, …, f k = σ of antiderivatives on [ x₀ − E , x₀ + E ]
-- (UAT.Act.Tower), Gk k (f 0) is a limit of σ-networks:
--
--   approx-tower   Approx (E − k ∣ h ∣) (Gk k (f 0))
--
-- where Approx r g says that for every m some shallow σ-network is within
-- 1/[1+ m ] of g on [ x₀ − r , x₀ + r ].  By induction on k.  For k = 0 it
-- is σ itself.  For k + 1 write Q = Gk k (f 0), whose derivative on the ball
-- of radius r = E − k ∣ h ∣ is Qd = Gk k (f 1) (UAT.Act.DiffEst, scaled), so
--     Gk (k+1) (f 0) x = h⁻¹ (Q (x + h) − Q x)
--                      ≈ (1/n) Σ_{c<n} Qd (x + c h/n)   (n = 1 + Nn)
-- with error 1/[1+ m ]: the Riemann sum of the derivative (Upstream.Derivative.
-- Riemann), for n large; the x + c h/n stay in the ball of radius r.  Each
-- Qd is replaced by the network of the induction hypothesis, translated
-- (Sum.precomp) and scaled (Ridge.scaleˢ), and the n terms are added
-- (Substitute.sumˢ).  No point is located on a grid.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.SmoothApprox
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
  using (+-mono-≤-≤; +-mono-≤ˡ; *-mono-≤-nonneg; -‿anti-≤; _⁻¹[_]; ⁻¹-inverse; ⁻¹-inverseˡ)
open import Function.Bundles using (module Equivalence)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣*∣≤; ∣+∣≤; ∣-∣≤; ∣∣≤-resp-≈; ∣∣≤-intro; ∣∣≤-lower; ∣∣≤-upper; ∣∣-cong; 0≤∣x∣; 0≤*0≤;
         *-mono-≤ˡ; ∣x*y∣≈∣x∣*∣y∣; ∣-x∣≈∣x∣; ∣∣≤-nonneg; ∣∣≤⇔)
open import Upstream.Field.Abs F L using (≈0⇒∣∣≤; 0≤⇒∣x∣≈x)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong; Σ-cong<; Σ-*ˡ; Σ-+; Σ--)
open import Upstream.Series.Base F L using (Σ-bound-const)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; bound-ℕ; 0≤1/[1+]; 1/[1+]-half)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import Data.Real.Abstract.Derivative.Base F L using (IsDerivative; _∈[_,_]; mk∈)
open import Data.Real.Abstract.Derivative.Rules F L using (derivative-const-*)
open import Upstream.Derivative.Riemann F L using (riemann-est)

open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ)
open import UAT.Act.Base F L using (Fun; Cong; Δ[_]; Δ[]-resp)
open import UAT.Act.Diff F L using (pow; pow-bound)
open import UAT.Act.DiffEst F L using (Chain; Δ[]-derivative)
open import UAT.Act.Sum F L using (precomp; ⟦precomp⟧)
open import UAT.Act.Ridge F L using (scaleˢ; ⟦scaleˢ⟧)
open import UAT.Act.Substitute F L using (sumˢ; ⟦sumˢ⟧)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

module _ (arch : IsArchimedean) (σ : Op₁ A) (cσ : Cong σ) (x₀ h : A) (nz : h # 0#) where

  ρ : A
  ρ = ∣ h ∣

  h⁻¹ : A
  h⁻¹ = h ⁻¹[ nz ]

  -- h⁻ᵏ Δ[ k ] h g
  Gk : ℕ → Fun → Fun
  Gk k g x = pow h⁻¹ k * Δ[ k ] h g x

  Gk-cong : ∀ k {g} → Cong g → Cong (Gk k g)
  Gk-cong k cg e = *-cong refl (Δ[]-resp k h cg e)

  -- g is within 1/[1+ m ] of shallow σ-networks on [ x₀ − r , x₀ + r ]
  Approx : A → Fun → Set _
  Approx r g = ∀ m → Σ[ M ∈ Shallow ]
    (∀ x → x ∈[ x₀ - r , x₀ + r ] → ∣ g x - ⟦ M ⟧ˢ 1 σ (λ _ → x) ∣ ≤ 1/[1+ m ])

  net-cong : ∀ N → Cong (λ y → ⟦ N ⟧ˢ 1 σ (λ _ → y))
  net-cong N e = +-cong refl
    (Σ-cong< (Shallow.h N) (λ j _ → *-cong refl (cσ (+-cong (+-cong refl (*-cong refl e)) refl))))

  ----------------------------------------------------------------------
  -- One step: the difference quotient of an antiderivative

  module Step (r r′ : A) (rr : (r′ + ρ) ≤ r) (Q Qd G : Fun) (cQ : Cong Q)
              (DQ : IsDerivative (x₀ - r) (x₀ + r) Q Qd)
              (G≈ : ∀ x → G x ≈ (h⁻¹ * (Q (x + h) - Q x)))
              (IH : Approx r Qd) (m : ℕ) where

    m₁ : ℕ
    m₁ = m ⊗ 1

    ε₁ : A
    ε₁ = 1/[1+ m₁ ]

    M₀ : Shallow
    M₀ = proj₁ (IH m₁)

    ωQ : ℕ
    ωQ = IsDerivative.ω DQ m₁

    Kb : Σ[ K ∈ ℕ ] (ρ ≤ fromℕ K)
    Kb = bound-ℕ arch ρ

    Nn n : ℕ
    Nn = ωQ ⊗ proj₁ Kb
    n  = suc Nn

    e τ : A
    e = 1/[1+ Nn ]
    τ = h * e

    ne : (fromℕ n * e) ≈ 1#
    ne = 1/[1+]-inverse Nn

    -- the cells have width ∣ τ ∣ = ρ e
    abs-τ : ∣ τ ∣ ≈ (ρ * e)
    abs-τ = trans (∣x*y∣≈∣x∣*∣y∣ h e) (*-cong refl (0≤⇒∣x∣≈x (0≤1/[1+] Nn)))

    τ-small : ∣ τ ∣ ≤ 1/[1+ ωQ ]
    τ-small = ≤-respˡ-≈ (sym abs-τ) (*1/[1+]-⊗≤ {c = ρ} (proj₁ Kb) ωQ (proj₂ Kb))

    -- the points x + c τ, c ≤ n, move x by at most ρ
    nρ : (fromℕ n * ∣ τ ∣) ≈ ρ
    nρ = trans (*-cong refl abs-τ)
         (trans (solve 3 (λ n ρ e → n :* (ρ :* e) := ρ :* (n :* e)) refl (fromℕ n) ρ e)
                (trans (*-cong refl ne) (*-identityʳ ρ)))

    shift-bd : ∀ c → c ℕ.≤ n → ∣ fromℕ c * τ ∣ ≤ ρ
    shift-bd c c≤n =
      ≤-respˡ-≈ (sym (trans (∣x*y∣≈∣x∣*∣y∣ (fromℕ c) τ) (*-cong (0≤⇒∣x∣≈x (0≤fromℕ c)) refl)))
        (≤-trans {fromℕ c * ∣ τ ∣} {fromℕ n * ∣ τ ∣} {ρ}
           (*-mono-≤-nonneg (0≤∣x∣ τ) (fromℕ-mono-≤ c≤n)) (≤-reflexive nρ))

    xc : A → ℕ → A
    xc x c = x + (fromℕ c * τ)

    mem : ∀ x → x ∈[ x₀ - r′ , x₀ + r′ ] → ∀ c → c ℕ.≤ n → xc x c ∈[ x₀ - r , x₀ + r ]
    mem x x∈ c c≤n = mk∈ lo hi
      where
      bds = Equivalence.to ∣∣≤⇔ (shift-bd c c≤n)

      lo : (x₀ - r) ≤ xc x c
      lo = ≤-trans {x₀ - r} {(x₀ - r′) + (- ρ)} {xc x c}
             (≤-respʳ-≈ (solve 3 (λ x r′ ρ → x :+ :- (r′ :+ ρ) := (x :- r′) :+ (:- ρ)) refl x₀ r′ ρ) (+-mono-≤ˡ x₀ (-‿anti-≤ rr)))
             (+-mono-≤-≤ (_∈[_,_].lo x∈) (proj₁ bds))

      hi : xc x c ≤ (x₀ + r)
      hi = ≤-trans {xc x c} {(x₀ + r′) + ρ} {x₀ + r}
             (+-mono-≤-≤ (_∈[_,_].hi x∈) (proj₂ bds))
             (≤-respˡ-≈ (sym (+-assoc x₀ r′ ρ)) (+-mono-≤ˡ x₀ rr))

    -- the Riemann sum of Qd at x with n cells
    S : A → A
    S x = Σ[< n ] λ c → Qd (xc x c)

    -- the network
    unitN : ℕ → Shallow
    unitN c = precomp 1 (λ _ → 1#) (fromℕ c * τ) (scaleˢ e M₀)

    Mnew : Shallow
    Mnew = sumˢ n unitN

    ⟦Mnew⟧ : ∀ x → ⟦ Mnew ⟧ˢ 1 σ (λ _ → x) ≈ (e * (Σ[< n ] λ c → ⟦ M₀ ⟧ˢ 1 σ (λ _ → xc x c)))
    ⟦Mnew⟧ x =
      trans (⟦sumˢ⟧ σ 1 n unitN (λ _ → x))
      (trans (Σ-cong n (λ c →
                trans (⟦precomp⟧ σ cσ 1 (λ _ → 1#) (fromℕ c * τ) (scaleˢ e M₀) (λ _ → x))
                (trans (⟦scaleˢ⟧ σ 1 e M₀ (λ _ → (Σ[< 1 ] λ i → 1# * x) + (fromℕ c * τ)))
                       (*-cong refl (net-cong M₀ (solve 3 (λ x c τ → (con (+ 0) :+ con (+ 1) :* x) :+ c :* τ := x :+ c :* τ) refl x (fromℕ c) τ))))))
             (Σ-*ˡ e (λ c → ⟦ M₀ ⟧ˢ 1 σ (λ _ → xc x c)) n))

    ----------------------------------------------------------------------
    -- the two errors

    ∣h⁻¹∣ρ : (∣ h⁻¹ ∣ * ρ) ≈ 1#
    ∣h⁻¹∣ρ = trans (sym (∣x*y∣≈∣x∣*∣y∣ h⁻¹ h)) (trans (∣∣-cong (⁻¹-inverseˡ nz)) (0≤⇒∣x∣≈x (<⇒≤ 0<1)))

    h⁻¹τ : (h⁻¹ * τ) ≈ e
    h⁻¹τ = trans (solve 3 (λ i h e → i :* (h :* e) := (i :* h) :* e) refl h⁻¹ h e)
                 (trans (*-cong (⁻¹-inverseˡ nz) refl) (*-identityˡ e))

    err₁ : ∀ x → x ∈[ x₀ - r′ , x₀ + r′ ] → ∣ G x - (e * S x) ∣ ≤ ε₁
    err₁ x x∈ =
      ∣∣≤-resp-≈ eq₁ (≤-respʳ-≈ eq₂ (∣*∣≤ {x = h⁻¹} {y = W′} {a = ∣ h⁻¹ ∣} {b = fromℕ n * (ε₁ * ∣ τ ∣)} ≤-refl
                                           (riemann-est DQ m₁ x τ n (mem x x∈) τ-small)))
      where
      W′ : A
      W′ = (Q (x + (fromℕ n * τ)) - Q (x + (fromℕ 0 * τ))) - (τ * S x)

      qh : (x + (fromℕ n * τ)) ≈ (x + h)
      qh = +-cong refl (trans (solve 3 (λ n h e → n :* (h :* e) := h :* (n :* e)) refl (fromℕ n) h e)
                              (trans (*-cong refl ne) (*-identityʳ h)))

      q0 : (x + (fromℕ 0 * τ)) ≈ x
      q0 = solve 2 (λ x τ → x :+ con (+ 0) :* τ := x) refl x τ

      eq₁ : (h⁻¹ * W′) ≈ (G x - (e * S x))
      eq₁ = trans (*-cong refl (+-cong (+-cong (cQ qh) (-‿cong (cQ q0))) refl))
            (trans (solve 4 (λ i A B T → i :* ((A :- B) :- T) := i :* (A :- B) :- (i :* T)) refl h⁻¹ (Q (x + h)) (Q x) (τ * S x))
                   (+-cong (sym (G≈ x))
                           (-‿cong (trans (solve 3 (λ i τ S → i :* (τ :* S) := (i :* τ) :* S) refl h⁻¹ τ (S x))
                                          (*-cong h⁻¹τ refl)))))

      eq₂ : (∣ h⁻¹ ∣ * (fromℕ n * (ε₁ * ∣ τ ∣))) ≈ ε₁
      eq₂ = trans (*-cong refl (*-cong refl (*-cong refl abs-τ)))
            (trans (solve 5 (λ a n ε ρ e → a :* (n :* (ε :* (ρ :* e))) := (a :* ρ) :* ((n :* e) :* ε)) refl ∣ h⁻¹ ∣ (fromℕ n) ε₁ ρ e)
                   (trans (*-cong ∣h⁻¹∣ρ (*-cong ne refl)) (trans (*-identityˡ _) (*-identityˡ _))))

    err₂ : ∀ x → x ∈[ x₀ - r′ , x₀ + r′ ] → ∣ (e * S x) - ⟦ Mnew ⟧ˢ 1 σ (λ _ → x) ∣ ≤ ε₁
    err₂ x x∈ =
      ∣∣≤-resp-≈ eq₃ (≤-respʳ-≈ eq₄ (∣*∣≤ {x = e} {y = T} {a = e} {b = fromℕ n * ε₁} (∣∣≤-nonneg (0≤1/[1+] Nn))
                                           (Σ-bound-const {e = λ c → Qd (xc x c) - ⟦ M₀ ⟧ˢ 1 σ (λ _ → xc x c)} {c = ε₁} n
                                              (λ c c<n → proj₂ (IH m₁) (xc x c) (mem x x∈ c (ℕP.<⇒≤ c<n))))))
      where
      T : A
      T = Σ[< n ] λ c → Qd (xc x c) - ⟦ M₀ ⟧ˢ 1 σ (λ _ → xc x c)

      eq₃ : (e * T) ≈ ((e * S x) - ⟦ Mnew ⟧ˢ 1 σ (λ _ → x))
      eq₃ = trans (*-cong refl (Σ-- (λ c → Qd (xc x c)) (λ c → ⟦ M₀ ⟧ˢ 1 σ (λ _ → xc x c)) n))
            (trans (solve 3 (λ e A B → e :* (A :- B) := e :* A :- e :* B) refl e (S x) (Σ[< n ] λ c → ⟦ M₀ ⟧ˢ 1 σ (λ _ → xc x c)))
                   (+-cong refl (-‿cong (sym (⟦Mnew⟧ x)))))

      eq₄ : (e * (fromℕ n * ε₁)) ≈ ε₁
      eq₄ = trans (solve 3 (λ e n ε → e :* (n :* ε) := (n :* e) :* ε) refl e (fromℕ n) ε₁)
                  (trans (*-cong ne refl) (*-identityˡ ε₁))

    result : Σ[ M ∈ Shallow ] (∀ x → x ∈[ x₀ - r′ , x₀ + r′ ] → ∣ G x - ⟦ M ⟧ˢ 1 σ (λ _ → x) ∣ ≤ 1/[1+ m ])
    result = Mnew , λ x x∈ →
      ≤-respʳ-≈ (1/[1+]-half m)
        (∣∣≤-resp-≈ (solve 3 (λ g s w → (g :- s) :+ (s :- w) := g :- w) refl (G x) (e * S x) (⟦ Mnew ⟧ˢ 1 σ (λ _ → x)))
                    (∣+∣≤ (err₁ x x∈) (err₂ x x∈)))

  ----------------------------------------------------------------------
  -- The tower

  module _ (E : A) where

    approx-tower : ∀ k (f : ℕ → Fun) → f k ≡ σ → Chain (x₀ - E) (x₀ + E) k f → (∀ i → Cong (f i)) →
                   Approx (E - (fromℕ k * ρ)) (Gk k (f 0))
    approx-tower zero f f0 ch cf m = unit , λ x x∈ → ≈0⇒∣∣≤ (≡.subst (λ g → ((1# * g x) - ⟦ unit ⟧ˢ 1 σ (λ _ → x)) ≈ 0#) (≡.sym f0) (eq-σ x)) (0≤1/[1+] m)
      where
      unit : Shallow
      unit = record { h = 1 ; w = λ _ _ → 1# ; b = λ _ → 0# ; c = λ _ → 1# ; c₀ = 0# }

      eq-σ : ∀ x → ((1# * σ x) - ⟦ unit ⟧ˢ 1 σ (λ _ → x)) ≈ 0#
      eq-σ x =
        trans (+-cong refl (-‿cong (trans (+-identityˡ _) (trans (+-identityˡ _)
                 (trans (*-identityˡ _) (cσ (solve 1 (λ x → (con (+ 0) :+ con (+ 1) :* x) :+ con (+ 0) := x) refl x)))))))
              (solve 2 (λ a b → con (+ 1) :* a :- a := con (+ 0)) refl (σ x) (σ x))
    approx-tower (suc k) f f≡ ch cf =
      λ m → Step.result r r′ rr Q Qd G (Gk-cong k (cf 0)) DQ G≈ IH m
      where
      r r′ : A
      r  = E - (fromℕ k * ρ)
      r′ = E - (fromℕ (suc k) * ρ)

      rr : (r′ + ρ) ≤ r
      rr = ≤-reflexive (solve 3 (λ E k ρ → (E :- (con (+ 1) :+ k) :* ρ) :+ ρ := E :- k :* ρ) refl E (fromℕ k) ρ)

      Q Qd G : Fun
      Q  = Gk k (f 0)
      Qd = Gk k (f 1)
      G  = Gk (suc k) (f 0)

      IH : Approx r Qd
      IH = approx-tower k (λ i → f (suc i)) f≡ (λ i i<k → ch (suc i) (s≤s i<k)) (λ i → cf (suc i))

      DΔ : IsDerivative (x₀ - r) (x₀ + r) (Δ[ k ] h (f 0)) (Δ[ k ] h (f 1))
      DΔ = Δ[]-derivative h ρ ≤-refl k (ch 0 (s≤s ℕ.z≤n))
             (≤-reflexive (solve 3 (λ x E kρ → (x :- E) :+ kρ := x :- (E :- kρ)) refl x₀ E (fromℕ k * ρ)))
             (≤-reflexive (solve 3 (λ x E kρ → (x :+ (E :- kρ)) :+ kρ := x :+ E) refl x₀ E (fromℕ k * ρ)))

      DQ : IsDerivative (x₀ - r) (x₀ + r) Q Qd
      DQ = derivative-const-* (pow h⁻¹ k) (proj₁ (bound-ℕ arch ∣ pow h⁻¹ k ∣)) (proj₂ (bound-ℕ arch ∣ pow h⁻¹ k ∣)) DΔ

      G≈ : ∀ x → G x ≈ (h⁻¹ * (Q (x + h) - Q x))
      G≈ x = solve 4 (λ i P D₁ D₀ → (i :* P) :* (D₁ :- D₀) := i :* (P :* D₁ :- P :* D₀)) refl
               h⁻¹ (pow h⁻¹ k) (Δ[ k ] h (f 0) (x + h)) (Δ[ k ] h (f 0) x)
