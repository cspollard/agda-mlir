{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sigmoidal activations (UAT.md, phase 7, step 4).
--
--   Sigmoidal σ       σ is bounded by B, and has limits 0 at −∞ and 1 at
--                     +∞ given by a modulus Y: ∣ σ x ∣ ≤ 1/[1+ n ] for
--                     x ≤ − Y n and ∣ σ x − 1 ∣ ≤ 1/[1+ n ] for x ≥ Y n.
--                     No continuity is needed: the logistic function,
--                     tanh (an affine image of it), the Heaviside step
--                     and the hard sigmoid are all covered.
--   sigmoidal-uat     IsArchimedean → Sigmoidal σ → ∀ l u → Shallow-UAT σ 1 l u
--   sigmoidal-approx  ApproxReLU σ (relu is uniformly continuous)
--
-- Proof (UAT.PL.Interval's grid, t k = l + k h, h = 1/[1+ M ]).  The
-- staircase of a target f with modulus ω is
--
--   S x = v 0 + Σ_{k<N} (v (k+1) − v k) · σ (Λ ((x − t k) + (x − t k) − h))
--
-- for the values v k of f at the clamped grid points, with Λ h ≥ Y.  On
-- the segment t j ≤ x ≤ t (j+1), the argument of unit k is at least h
-- (so σ is near 1) for k < j and at most −h (σ is near 0) for k > j;
-- only unit j is not controlled, and σ is bounded by B there.  So
--
--   S x − v j = Σ_{k<j} D k (σ_k − 1) + D j σ_j + Σ_{k>j} D k σ_k,
--
-- with ∣ D k ∣ = ∣ v (k+1) − v k ∣ ≤ ε_f for every k (neighbouring
-- grid points are within h): the first and last sums are at most
-- N · ε_f · ε_σ ≤ ε_f when ε_σ = 1/[1+ N ], the middle term at most
-- B ε_f, and ∣ f x − v j ∣ ≤ ε_f.  In all (B + 2) ε_f, which is made
-- 1/[1+ n ] by the choice of ε_f.  The segment is found under a double
-- negation (Grid.locate), absorbed by the ≤ goal.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Sigmoidal
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s; _∸_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-+; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; fromℕ≤suc; bound-ℕ; fromℕ-*)
open import Data.Real.Abstract.Field.Abs F L
open IsPseudoOrderedLattice L using (x⊓y≤y)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-split; Σ-telescope; Σ-≡; Σ--)

open import Upstream.Field.Abs F L using (∣x⊓u-y⊓u∣≤)
open import Upstream.Field.Properties F using (≤⇒-≤0)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import Upstream.Lattice.Properties L using (x≤y⇒x⊓y≈x)
open import Upstream.Order.Properties isPseudoOrder using (¬¬-≤)
open import Upstream.Series.Base F L using (Σ-bound-const)

open import UAT.Base F L
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ)
open import UAT.PL.Interval F L using (module Grid)
open import UAT.Act.Base F L using (Shallow-UAT; ApproxReLU)
open import UAT.Act.Transfer F L using (approxReLU)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The hypothesis

record Sigmoidal (σ : Op₁ A) : Set (a ⊔ˡ ℓ₃) where
  field
    B   : A
    bdd : ∀ x → ∣ σ x ∣ ≤ B
    Y   : ℕ → A
    lo  : ∀ n x → x ≤ - Y n → ∣ σ x ∣ ≤ 1/[1+ n ]
    hi  : ∀ n x → Y n ≤ x → ∣ σ x - 1# ∣ ≤ 1/[1+ n ]

------------------------------------------------------------------------
-- The theorem

module _ (arch : IsArchimedean) (σ : Op₁ A) (S : Sigmoidal σ) where

  open Sigmoidal S

  sigmoidal-uat : ∀ l u → Shallow-UAT σ 1 l u
  sigmoidal-uat l u f uc n = net , within
    where
    open IsUniformlyContinuousᴮ uc

    l₀ u₀ : A
    l₀ = l 0
    u₀ = u 0

    -- the error budget: (B + 2) ε_f ≤ 1/[1+ n ]
    cB : A
    cB = B + (1# + 1#)

    kB : ℕ
    kB = proj₁ (bound-ℕ arch cB)

    cB≤kB : cB ≤ fromℕ kB
    cB≤kB = proj₂ (bound-ℕ arch cB)

    p : ℕ
    p = n ⊗ kB

    εf : A
    εf = 1/[1+ p ]

    -- the grid
    M : ℕ
    M = ω p

    K′ : ℕ
    K′ = proj₁ (bound-ℕ arch (u₀ - l₀))

    N′ : ℕ
    N′ = K′ ℕ.* suc M

    module G₀ = Grid l₀ u₀ M 0 (λ _ → 0#)

    pt : ℕ → Point
    pt k _ = G₀.t k ⊓ u₀

    v : ℕ → A
    v k = f (pt k)

    open Grid l₀ u₀ M N′ v

    -- the sigmoid's tails: ε_σ = 1/[1+ N ], and Λ h ≥ Y N
    εσ : A
    εσ = 1/[1+ N ]

    KY : ℕ
    KY = proj₁ (bound-ℕ arch (Y N))

    Y≤KY : Y N ≤ fromℕ KY
    Y≤KY = proj₂ (bound-ℕ arch (Y N))

    Λ : A
    Λ = fromℕ KY * s

    0≤Λ : 0# ≤ Λ
    0≤Λ = 0≤*0≤ (0≤fromℕ KY) 0≤s

    Λh : (Λ * h) ≈ fromℕ KY
    Λh = trans (*-assoc (fromℕ KY) s h) (trans (*-cong refl s*h) (*-identityʳ (fromℕ KY)))

    -- N ε_σ ≤ 1
    Nεσ : (fromℕ N * εσ) ≤ 1#
    Nεσ = ≤-respʳ-≈ (1/[1+]-inverse N)
                    (*-mono-≤-nonneg (0≤1/[1+] N) (fromℕ≤suc N))

    -- the unit k: weight 2Λ, bias −Λ (2 t k + h)
    net : Shallow
    net = record
      { h  = N
      ; w  = λ _ _ → Λ + Λ
      ; b  = λ k → - (Λ * ((t k + t k) + h))
      ; c  = λ k → v (suc k) - v k
      ; c₀ = v 0
      }

    -- The pre-activation of unit k at y.
    arg : ℕ → A → A
    arg k y = (0# + ((Λ + Λ) * y)) + (- (Λ * ((t k + t k) + h)))

    arg≈ : ∀ k y → arg k y ≈ (Λ * (((y - t k) + (y - t k)) - h))
    arg≈ k y = solve 4 (λ Λ y tk h → (con (+ 0) :+ (Λ :+ Λ) :* y) :+ (:- (Λ :* ((tk :+ tk) :+ h)))
                                    := Λ :* (((y :- tk) :+ (y :- tk)) :- h))
                       refl Λ y (t k) h

    -- σ at the units far below and far above
    far-below : ∀ y k → h ≤ (((y - t k) + (y - t k)) - h) → Y N ≤ arg k y
    far-below y k h≤g =
      ≤-respʳ-≈ (sym (arg≈ k y))
        (≤-trans Y≤KY (≤-respˡ-≈ Λh (*-mono-≤ˡ 0≤Λ h≤g)))

    far-above : ∀ y k → (((y - t k) + (y - t k)) - h) ≤ (- h) → arg k y ≤ (- Y N)
    far-above y k g≤-h =
      ≤-trans (≤-respʳ-≈ (trans (solve 2 (λ a b → a :* (:- b) := :- (a :* b)) refl Λ h)
                                (-‿cong Λh))
                         (≤-respˡ-≈ (sym (arg≈ k y)) (*-mono-≤ˡ 0≤Λ g≤-h)))
              (-‿anti-≤ Y≤KY)

    ------------------------------------------------------------------
    -- Within the box

    within : Within 1 n l u f (λ x → ⟦ net ⟧ˢ 1 σ x)
    within x x∈ =
      ¬¬-≤ (locate N′ l≤y (≤-trans y≤u u≤tN))
           (λ { (j , j≤N′ , tj≤y , y≤tj1) → seg j≤N′ tj≤y y≤tj1 })
      where
      y : A
      y = x 0

      a∈ : y ∈[ l₀ , u₀ ]
      a∈ = x∈ 0 (s≤s z≤n)

      l≤y : l₀ ≤ y
      l≤y = _∈[_,_].lo a∈

      y≤u : y ≤ u₀
      y≤u = _∈[_,_].hi a∈

      -- The grid reaches past u.
      u≤tN : u₀ ≤ t N
      u≤tN = ≤-trans u≤tN′ (t-mono (ℕP.n≤1+n N′))
        where
        tN′≈ : t N′ ≈ (l₀ + fromℕ K′)
        tN′≈ = +-cong refl
                 (trans (*-cong (fromℕ-* K′ (suc M)) refl)
                 (trans (*-assoc (fromℕ K′) s h)
                 (trans (*-cong refl s*h) (*-identityʳ (fromℕ K′)))))
        u≤tN′ : u₀ ≤ t N′
        u≤tN′ = ≤-respʳ-≈ (sym tN′≈)
                  (≤-respˡ-≈ (solve 2 (λ l u → l :+ (u :- l) := u) refl l₀ u₀)
                    (+-mono-≤ˡ l₀ (proj₂ (bound-ℕ arch (u₀ - l₀)))))

      pt∈ : ∀ k → _∈ᴮ[_,_] {1} (pt k) l u
      pt∈ k zero    _ = mk∈ (⊓-glb (≤-trans (≤-respʳ-≈ (sym t-0) ≤-refl) (t-mono {0} {k} z≤n))
                                   (≤-trans l≤y y≤u))
                            (x⊓y≤y (t k) u₀)
      pt∈ k (suc i) (s≤s ())

      -- neighbouring values are within ε_f
      D≤ : ∀ k → ∣ v (suc k) - v k ∣ ≤ εf
      D≤ k = est p (pt (suc k)) (pt k) (pt∈ (suc k)) (pt∈ k) close
        where
        step : ∣ t (suc k) - t k ∣ ≤ h
        step = ∣∣≤-resp-≈ (sym (trans (+-cong (t-suc k) refl)
                                      (solve 2 (λ a h → (a :+ h) :- a := h) refl (t k) h)))
                          (∣∣≤-nonneg 0≤h)
        close : Close 1 h (pt (suc k)) (pt k)
        close zero    _ = ∣x⊓u-y⊓u∣≤ step
        close (suc i) (s≤s ())

      seg : ∀ {j} → j ℕ.≤ N′ → t j ≤ y → y ≤ t (suc j) →
            ∣ f x - ⟦ net ⟧ˢ 1 σ x ∣ ≤ 1/[1+ n ]
      seg {j} j≤N′ tj≤y y≤tj1 =
        ≤-trans (∣∣≤-resp-≈ (sym ident) (∣-∣≤ near-j (∣+∣≤ (∣+∣≤ bdE₁ bdM) bdR)))
                (≤-trans total (*1/[1+]-⊗≤ kB n cB≤kB))
        where
        r : ℕ
        r = N′ ∸ j

        N≡ : suc j ℕ.+ r ≡ N
        N≡ = ≡.cong suc (ℕP.m+[n∸m]≡n j≤N′)

        sg : ℕ → A
        sg k = σ (arg k y)

        term : ℕ → A
        term k = (v (suc k) - v k) * sg k

        -- unit k below, at and above j
        below : ∀ k → suc k ℕ.≤ j → ∣ sg k - 1# ∣ ≤ εσ
        below k sk≤j = hi N (arg k y) (far-below y k h≤g)
          where
          tk1≤y : t (suc k) ≤ y
          tk1≤y = ≤-trans (t-mono sk≤j) tj≤y

          h≤z : h ≤ (y - t k)
          h≤z = ≤-respˡ-≈ (trans (+-cong (t-suc k) refl)
                                 (solve 2 (λ a h → (a :+ h) :- a := h) refl (t k) h))
                          (+-mono-≤ (- t k) tk1≤y)

          h≤g : h ≤ (((y - t k) + (y - t k)) - h)
          h≤g = 0≤-⇒≤ (≤-respʳ-≈ (sym (solve 2 (λ z h → ((z :+ z) :- h) :- h := (z :- h) :+ (z :- h))
                                              refl (y - t k) h))
                                 (0≤+0≤ (≤⇒0≤- h≤z) (≤⇒0≤- h≤z)))

        above : ∀ i → ∣ sg (suc j ℕ.+ i) ∣ ≤ εσ
        above i = lo N (arg k y) (far-above y k g≤-h)
          where
          k : ℕ
          k = suc j ℕ.+ i

          y≤tk : y ≤ t k
          y≤tk = ≤-trans y≤tj1 (t-mono (ℕP.m≤m+n (suc j) i))

          z≤0 : (y - t k) ≤ 0#
          z≤0 = ≤⇒-≤0 y≤tk

          g≤-h : (((y - t k) + (y - t k)) - h) ≤ (- h)
          g≤-h = ≤-respʳ-≈ (+-identityˡ (- h))
                   (+-mono-≤ (- h) (≤-respʳ-≈ (+-identityˡ 0#) (+-mono-≤-≤ z≤0 z≤0)))

        -- the sum, split at j
        N-split : (Σ[< N ] term) ≈ (((Σ[< j ] term) + term j) + (Σ[< r ] (λ i → term (suc j ℕ.+ i))))
        N-split = trans (sym (Σ-≡ term N≡)) (Σ-split term (suc j) r)

        A₀ M₀ R₀ : A
        A₀ = Σ[< j ] term
        M₀ = term j
        R₀ = Σ[< r ] (λ i → term (suc j ℕ.+ i))

        -- the error of the units below j, against the steps of v
        E₁ : A
        E₁ = A₀ - (v j - v 0)

        E₁≈ : E₁ ≈ (Σ[< j ] λ k → (v (suc k) - v k) * (sg k - 1#))
        E₁≈ = trans (+-cong refl (-‿cong (sym (Σ-telescope v j))))
              (trans (sym (Σ-- term (λ k → v (suc k) - v k) j))
                     (Σ-cong j (λ k → solve 3 (λ d s _ → d :* s :- d := d :* (s :- con (+ 1)))
                                              refl (v (suc k) - v k) (sg k) 0#)))

        c : A
        c = εf * εσ

        bdE₁ : ∣ E₁ ∣ ≤ (fromℕ j * c)
        bdE₁ = ≤-respˡ-≈ (∣∣-cong (sym E₁≈))
                 (Σ-bound-const j (λ k k<j → ∣*∣≤ (D≤ k) (below k k<j)))

        bdM : ∣ M₀ ∣ ≤ (εf * B)
        bdM = ∣*∣≤ (D≤ j) (bdd (arg j y))

        bdR : ∣ R₀ ∣ ≤ (fromℕ r * c)
        bdR = Σ-bound-const r (λ i _ → ∣*∣≤ (D≤ (suc j ℕ.+ i)) (above i))

        near-j : ∣ f x - v j ∣ ≤ εf
        near-j = est p x (pt j) x∈ (pt∈ j) close
          where
          close : Close 1 h x (pt j)
          close zero    _ =
            ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (x≤y⇒x⊓y≈x (≤-trans tj≤y y≤u)))))
              (∣∣≤-intro (-≤h {j} y≤tj1)
                         (≤-trans (≤-respˡ-≈ (solve 2 (λ x tj → tj :- x := :- (x :- tj)) refl y (t j))
                                             (≤⇒-≤0 tj≤y))
                                  0≤h))
          close (suc i) (s≤s ())

        ident : (f x - ⟦ net ⟧ˢ 1 σ x) ≈ ((f x - v j) - ((E₁ + M₀) + R₀))
        ident =
          trans (+-cong refl (-‿cong (+-cong refl N-split′)))
                (solve 6 (λ fx vj v0 a m rr → fx :- (v0 :+ ((a :+ m) :+ rr))
                                              := (fx :- vj) :- (((a :- (vj :- v0)) :+ m) :+ rr))
                         refl (f x) (v j) (v 0) A₀ M₀ R₀)
          where
          N-split′ : (Σ[< N ] (λ k → (v (suc k) - v k) * σ ((Σ[< 1 ] λ i → (Λ + Λ) * x i) + (- (Λ * ((t k + t k) + h))))))
                     ≈ ((A₀ + M₀) + R₀)
          N-split′ = N-split

        -- the counting: (j + r) c ≤ ε_f
        count : ((fromℕ j * c) + (fromℕ r * c)) ≤ εf
        count = ≤-respˡ-≈ (trans (*-cong (fromℕ-+ j r) refl) (distribʳ c (fromℕ j) (fromℕ r)))
                  (≤-trans (*-mono-≤-nonneg 0≤c (fromℕ-mono-≤ jr≤N))
                  (≤-respʳ-≈ (*-identityʳ εf)
                    (≤-respˡ-≈ (sym (solve 3 (λ nn e s → nn :* (e :* s) := e :* (nn :* s))
                                           refl (fromℕ N) εf εσ))
                               (*-mono-≤ˡ 0≤εf Nεσ))))
          where
          0≤εf : 0# ≤ εf
          0≤εf = 0≤1/[1+] p
          0≤c : 0# ≤ c
          0≤c = 0≤*0≤ 0≤εf (0≤1/[1+] N)
          jr≤N : (j ℕ.+ r) ℕ.≤ N
          jr≤N = ℕP.≤-trans (ℕP.≤-reflexive (ℕP.m+[n∸m]≡n j≤N′)) (ℕP.n≤1+n N′)

        total : (εf + (((fromℕ j * c) + (εf * B)) + (fromℕ r * c))) ≤ (cB * εf)
        total =
          ≤-respʳ-≈ (solve 2 (λ e b → e :+ (e :+ e :* b) := (b :+ (con (+ 1) :+ con (+ 1))) :* e)
                           refl εf B)
            (≤-respˡ-≈ (sym (solve 4 (λ e jc eb rc → e :+ ((jc :+ eb) :+ rc) := e :+ ((jc :+ rc) :+ eb))
                                refl εf (fromℕ j * c) (εf * B) (fromℕ r * c)))
              (+-mono-≤ˡ εf (+-mono-≤ (εf * B) count)))

  sigmoidal-approx : ApproxReLU σ
  sigmoidal-approx = approxReLU σ (sigmoidal-uat)
