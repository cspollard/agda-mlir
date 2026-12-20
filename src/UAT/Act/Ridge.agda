{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Shallow σ-networks in every dimension from dimension one (UAT.md,
-- phase 7, step 5).
--
--   Approx σ d l u f      for every n some shallow σ-network is within
--                         1/[1+ n ] of f on the box
--   A-cong, A-+           closure under pointwise ≈ and sums (UAT.Act.Sum's ⊕)
--   Bd, lin-bound         ∣ w · x + β ∣ ≤ Σᵢ ∣wᵢ∣ (∣lᵢ∣ + ∣uᵢ∣) + ∣β∣ on the box
--
--   scaleˢ, ⟦scaleˢ⟧      the network c · N
--   ApproxPow σ           for every power k, range R and n some shallow
--                         σ-network is within 1/[1+ n ] of tᵏ on [−R, R]
--
-- For σ respecting ≈:
--
--   approx-pow            from universality on every interval (hypothesis
--                         U1 : ∀ l u → Shallow-UAT σ 1 l u): tᵏ is uniformly
--                         continuous on [−R, R] (UAT.Act.Diff.pow-lip)
--   approx-ridge          from ApproxPow σ: c · (w · x + β)ᵏ is approximated
--                         on the box: it is c times the one-dimensional
--                         target tᵏ on [−R, R] (R a natural bound for the
--                         form), and a one-dimensional network composes with
--                         the form
--   approx-RS             every ridge sum is approximated
--   pow-uat               ApproxPow σ gives ∀ d l u → Shallow-UAT σ d l u
--   ridge-uat             the same from U1 (pow-uat ∘ approx-pow)
--
-- pow-uat is Bernstein on boxes (phase 4) written as a ridge sum
-- (UAT.Act.RidgeSum), each term approximated to within an equal share of
-- 1/[1+ n ] after the Bernstein error 1/[1+ n⊗1 ]; the error budget is
-- carried by the moduli, so only IsArchimedean is assumed.  Step 6
-- (UAT.Act.Smooth) proves ApproxPow directly, with no ReLU-like input.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Ridge
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; +-mono-≤-≤; *-mono-≤-nonneg; 0≤+0≤; -‿anti-≤)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣+∣≤; ∣*∣≤; ∣∣≤-nonneg; 0≤∣x∣; ∣∣≤-resp-≈; ∣∣≤-intro; ∣∣≤-lower; ∣∣≤-upper;
         x≤∣x∣; ∣∣≤-mono; ≤⇒0≤-; 0≤*0≤; *-mono-≤ˡ; ∣x*y∣≈∣x∣*∣y∣; ∣-∣≤; 0≤bound; ∣∣-cong)
open import Upstream.Field.Abs F L using (≈0⇒∣∣≤)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; bound-ℕ; 0≤1/[1+]; 1/[1+]-half; fromℕ≤suc; 1≤fromℕ-suc)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-*ˡ; Σ-∣∣≤; Σ-mono<; abs)

open import UAT.Base F L
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ)
open import UAT.Act.Base F L using (Shallow-UAT; Cong)
open import UAT.Act.Sum F L using (_⊕_; ⟦⊕⟧; lin; precomp; ⟦precomp⟧)
open import UAT.Act.Diff F L using (pow; pow-cong; pow-nonneg; pow-bound; ≤+nonneg; pow-lip)
open import UAT.Act.RidgeSum F L using (RS; ridge; radd; RS-Bernᴮ)
open import UAT.Poly.Bernstein F L using (Bernᴮ; bernstein-box)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The range of a ridge form on a box

box-abs : ∀ {x l u} → x ∈[ l , u ] → ∣ x ∣ ≤ (∣ l ∣ + ∣ u ∣)
box-abs {x} {l} {u} (mk∈ lo hi) = ∣∣≤-intro up dn
  where
  up : x ≤ (∣ l ∣ + ∣ u ∣)
  up = ≤-trans hi (≤-trans (x≤∣x∣ u)
         (≤-respˡ-≈ (+-identityˡ ∣ u ∣) (+-mono-≤-≤ (0≤∣x∣ l) ≤-refl)))
  dn : (- x) ≤ (∣ l ∣ + ∣ u ∣)
  dn = ≤-trans (-‿anti-≤ lo) (≤-trans (∣∣≤-upper {x = l} ≤-refl) (≤+nonneg (0≤∣x∣ u)))

-- a bound for ∣ w · x + β ∣ on the box, independent of x
Bd : ℕ → (ℕ → A) → Point → Point → A → A
Bd d w l u β = (Σ[< d ] λ i → ∣ w i ∣ * (∣ l i ∣ + ∣ u i ∣)) + ∣ β ∣

lin-bound : ∀ d w l u β {x} → _∈ᴮ[_,_] {d} x l u → ∣ lin d w x + β ∣ ≤ Bd d w l u β
lin-bound d w l u β {x} x∈ =
  ∣+∣≤ (≤-trans (Σ-∣∣≤ (λ i → w i * x i) d)
                (Σ-mono< d (λ i i<d → ∣*∣≤ ≤-refl (box-abs (x∈ i i<d))))) ≤-refl

------------------------------------------------------------------------
-- Approximation by networks

Approx : Op₁ A → ∀ d (l u : Point) → (Point → A) → Set _
Approx σ d l u f = ∀ n → Σ[ N ∈ Shallow ] Within d n l u f (⟦ N ⟧ˢ d σ)

module _ (σ : Op₁ A) where

  A-cong : ∀ {d l u f g} → (∀ x → f x ≈ g x) → Approx σ d l u f → Approx σ d l u g
  A-cong e p n = proj₁ (p n) , λ x x∈ → ∣∣≤-resp-≈ (+-cong (e x) refl) (proj₂ (p n) x x∈)

  A-+ : ∀ {d l u f g} → Approx σ d l u f → Approx σ d l u g → Approx σ d l u (λ x → f x + g x)
  A-+ {d} {l} {u} {f} {g} p q n = (proj₁ (p e) ⊕ proj₁ (q e)) , within
    where
    e = n ⊗ 1
    within : Within d n l u (λ x → f x + g x) (⟦ proj₁ (p e) ⊕ proj₁ (q e) ⟧ˢ d σ)
    within x x∈ =
      ≤-respʳ-≈ (1/[1+]-half n)
        (∣∣≤-resp-≈ (trans (solve 4 (λ f g N M → (f :- N) :+ (g :- M) := (f :+ g) :- (N :+ M)) refl
                                  (f x) (g x) (⟦ proj₁ (p e) ⟧ˢ d σ x) (⟦ proj₁ (q e) ⟧ˢ d σ x))
                           (+-cong refl (-‿cong (sym (⟦⊕⟧ σ d (proj₁ (p e)) (proj₁ (q e)) x)))))
                  (∣+∣≤ (proj₂ (p e) x x∈) (proj₂ (q e) x x∈)))

-- Scaling the output of a network.
scaleˢ : A → Shallow → Shallow
scaleˢ c N = record
  { h = Shallow.h N ; w = Shallow.w N ; b = Shallow.b N
  ; c = λ j → c * Shallow.c N j ; c₀ = c * Shallow.c₀ N }

⟦scaleˢ⟧ : ∀ σ d c N x → ⟦ scaleˢ c N ⟧ˢ d σ x ≈ (c * ⟦ N ⟧ˢ d σ x)
⟦scaleˢ⟧ σ d c N x =
  trans (+-cong refl (trans (Σ-cong (Shallow.h N) (λ j → *-assoc c _ _)) (Σ-*ˡ c _ (Shallow.h N))))
        (sym (distribˡ c _ _))

-- Monomials, one-dimensional: for every power k and range R some shallow
-- σ-network is within 1/[1+ n ] of tᵏ on [−R, R].
ApproxPow : Op₁ A → Set _
ApproxPow σ = ∀ (k R n : ℕ) → Σ[ N ∈ Shallow ]
  (∀ t → ∣ t ∣ ≤ fromℕ R → ∣ pow t k - ⟦ N ⟧ˢ 1 σ (λ _ → t) ∣ ≤ 1/[1+ n ])

-- Universality on every interval gives the monomials: tᵏ is uniformly
-- continuous on [−R, R] (UAT.Act.Diff.pow-lip).
module _ (arch : IsArchimedean) (σ : Op₁ A) (U1 : ∀ l u → Shallow-UAT σ 1 l u) where

  approx-pow : ApproxPow σ
  approx-pow k R n = proj₁ (U1 box₁ˡ box₁ᵘ f₁ uc n) ,
                     λ t ht → proj₂ (U1 box₁ˡ box₁ᵘ f₁ uc n) (λ _ → t)
                                    (λ i _ → mem₁ (≤-trans ht (fromℕ≤suc R)))
    where
    RA = fromℕ (suc R)

    1≤RA : 1# ≤ RA
    1≤RA = 1≤fromℕ-suc R

    box₁ˡ box₁ᵘ : Point
    box₁ˡ _ = - RA
    box₁ᵘ _ = RA

    f₁ : Point → A
    f₁ y = pow (y 0) k

    Kp = fromℕ k * pow RA k
    Λ  = proj₁ (bound-ℕ arch Kp)

    abs₁ : ∀ {t} → t ∈[ - RA , RA ] → ∣ t ∣ ≤ RA
    abs₁ (mk∈ lo hi) = ∣∣≤-intro hi (≤-respʳ-≈ (solve 1 (λ t → :- (:- t) := t) refl RA) (-‿anti-≤ lo))

    mem₁ : ∀ {t} → ∣ t ∣ ≤ RA → t ∈[ - RA , RA ]
    mem₁ {t} h = mk∈ (≤-respʳ-≈ (solve 1 (λ t → :- (:- t) := t) refl t) (-‿anti-≤ (∣∣≤-upper h))) (∣∣≤-lower h)

    uc : IsUniformlyContinuousᴮ 1 box₁ˡ box₁ᵘ f₁
    uc = record { ω = λ n → n ⊗ Λ ; est = est }
      where
      est : ∀ n y y′ → _∈ᴮ[_,_] {1} y box₁ˡ box₁ᵘ → _∈ᴮ[_,_] {1} y′ box₁ˡ box₁ᵘ →
            Close 1 1/[1+ n ⊗ Λ ] y y′ → ∣ f₁ y - f₁ y′ ∣ ≤ 1/[1+ n ]
      est n y y′ y∈ y′∈ cl =
        ≤-trans (pow-lip k 1≤RA (abs₁ (y∈ 0 (s≤s ℕ.z≤n))) (abs₁ (y′∈ 0 (s≤s ℕ.z≤n))))
        (≤-trans (*-mono-≤ˡ 0≤Kp (cl 0 (s≤s ℕ.z≤n)))
                 (*1/[1+]-⊗≤ {c = Kp} Λ n (proj₂ (bound-ℕ arch Kp))))
        where
        0≤Kp : 0# ≤ Kp
        0≤Kp = 0≤*0≤ (0≤fromℕ k) (pow-nonneg k (≤-trans (<⇒≤ 0<1) 1≤RA))

module _ (arch : IsArchimedean) (σ : Op₁ A) (cσ : Cong σ) (AP : ApproxPow σ) where

  -- c · (w · x + β)ᵏ is approximated on the box: it is a one-dimensional
  -- target on [−R, R], and a one-dimensional network composes with the form.
  approx-ridge : ∀ d l u c w β k → Approx σ d l u (λ x → c * pow (lin d w x + β) k)
  approx-ridge d l u c w β k n = precomp d w β (scaleˢ c N) , within
    where
    Bq = Bd d w l u β
    R′ = proj₁ (bound-ℕ arch Bq)
    Bq≤R′ : Bq ≤ fromℕ R′
    Bq≤R′ = proj₂ (bound-ℕ arch Bq)

    Λ = proj₁ (bound-ℕ arch ∣ c ∣)

    N = proj₁ (AP k R′ (n ⊗ Λ))

    within : Within d n l u (λ x → c * pow (lin d w x + β) k) (⟦ precomp d w β (scaleˢ c N) ⟧ˢ d σ)
    within x x∈ =
      ≤-trans (∣∣≤-resp-≈ (trans (sym (solve 3 (λ c P V → c :* P :- c :* V := c :* (P :- V)) refl c P V))
                                 (+-cong refl (-‿cong (sym eq))))
                          (∣*∣≤ {x = c} {a = ∣ c ∣} ≤-refl (proj₂ (AP k R′ (n ⊗ Λ)) s (≤-trans (lin-bound d w l u β x∈) Bq≤R′))))
              (*1/[1+]-⊗≤ {c = ∣ c ∣} Λ n (proj₂ (bound-ℕ arch ∣ c ∣)))
      where
      s = lin d w x + β
      P = pow s k
      V = ⟦ N ⟧ˢ 1 σ (λ _ → s)
      eq : ⟦ precomp d w β (scaleˢ c N) ⟧ˢ d σ x ≈ (c * V)
      eq = trans (⟦precomp⟧ σ cσ d w β (scaleˢ c N) x) (⟦scaleˢ⟧ σ 1 c N (λ _ → s))

  approx-RS : ∀ {d l u f} → RS d f → Approx σ d l u f
  approx-RS {d} {l} {u} (ridge c w β k e) = A-cong σ (λ x → sym (e x)) (approx-ridge d l u c w β k)
  approx-RS (radd p q e) = A-cong σ (λ x → sym (e x)) (A-+ σ (approx-RS p) (approx-RS q))

  -- Shallow σ-networks are universal on every box in Aᵈ as soon as they
  -- approximate the monomials on every interval.
  pow-uat : ∀ d l u → Shallow-UAT σ d l u
  pow-uat d l u f uc n = proj₁ ap , within
    where
    e  = n ⊗ 1
    bb = bernstein-box arch d l u f uc e
    K′ = proj₁ bb
    m  = proj₁ (proj₂ bb)
    ap = approx-RS {d} {l} {u} (RS-Bernᴮ l u K′ m f) e

    within : Within d n l u f (⟦ proj₁ ap ⟧ˢ d σ)
    within x x∈ =
      ≤-respʳ-≈ (1/[1+]-half n)
        (∣∣≤-resp-≈ (solve 3 (λ f B N → (f :- B) :+ (B :- N) := f :- N) refl (f x) (Bernᴮ d l u K′ m f x) (⟦ proj₁ ap ⟧ˢ d σ x))
                    (∣+∣≤ (proj₂ (proj₂ bb) x x∈) (proj₂ ap x x∈)))

-- ... in particular as soon as they are universal on every interval.
ridge-uat : IsArchimedean → ∀ σ → Cong σ → (∀ l u → Shallow-UAT σ 1 l u) → ∀ d l u → Shallow-UAT σ d l u
ridge-uat arch σ cσ U1 = pow-uat arch σ cσ (approx-pow arch σ U1)
