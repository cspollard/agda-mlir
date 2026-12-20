{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- ReLU-like activations (UAT.md, phase 7, step 3).
--
--   ReLULike C σ      ∣ σ x − relu x ∣ ≤ C for every x (softplus with
--                     C = log 2, SiLU, GELU, ELU, Mish)
--   relu-like-approx  ReLULike C σ, Archimedean: ApproxReLU σ, by one
--                     unit: σ(λ t)/λ is within C/λ of relu t, for every t
--                     (relu (λ t) = λ relu t), so no range bound R is
--                     needed; λ = 1 + (n ⊗ K) for a natural K ≥ C
--   Leaky α σ         σ x ≈ α x + (1 − α) relu x (leaky ReLU with slope
--                     α; α = 0 is relu itself)
--   leaky-approx      Leaky α σ, 1 − α² # 0: ApproxReLU σ with no error,
--                     by two units:
--                       relu t = (σ t + α σ(− t)) / (1 − α²)
--
-- Both feed UAT.Act.Transfer:
--
--   relu-like-shallow-1, relu-like-deep-log, and the same for leaky:
--   σ-networks are universal on every interval in one hidden layer, and
--   on every box of dimension d at depth suc ⌈log₂ (suc d)⌉.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.ReLULike
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Logarithm using (⌈log₂_⌉)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (⊔-cong)
open import Data.Real.Abstract.Field.Properties F using (⁻¹-inverse; _⁻¹[_])
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; bound-ℕ)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣∣≤-nonneg; ∣*∣≤; ∣x-y∣≈∣y-x∣; ∣∣≤-resp-≈)
open import Upstream.Field.Abs F L using (≈0⇒∣∣≤)
open import Upstream.Field.Lattice F L using ([c*x]⊔0; [-x]⊔0)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)

open import UAT.Base F L
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ; relu)
open import UAT.Act.Base F L
open import UAT.Act.Transfer F L using (shallow-transfer; deep-uat-log)
open import UAT.ReLU.Interval F L using (relu-uat)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

relu-cong : ∀ {y z} → y ≈ z → relu y ≈ relu z
relu-cong y≈z = ⊔-cong y≈z refl

------------------------------------------------------------------------
-- Within a constant of relu

ReLULike : A → Op₁ A → Set _
ReLULike C σ = ∀ x → ∣ σ x - relu x ∣ ≤ C

unit-net : A → A → Shallow
unit-net μ s = record { h = 1 ; w = λ _ _ → s ; b = λ _ → 0# ; c = λ _ → μ ; c₀ = 0# }

relu-like-approx : IsArchimedean → ∀ {σ C} → ReLULike C σ → ApproxReLU σ
relu-like-approx arch {σ} {C} hσ R n = unit-net μ s , λ t _ → est t
  where
  K : ℕ
  K = proj₁ (bound-ℕ arch C)

  C≤K : C ≤ fromℕ K
  C≤K = proj₂ (bound-ℕ arch C)

  m : ℕ
  m = n ⊗ K

  μ s : A
  μ = 1/[1+ m ]
  s = fromℕ (suc m)

  μs : (μ * s) ≈ 1#
  μs = trans (*-comm μ s) (1/[1+]-inverse m)

  est : ∀ t → ∣ relu t - ⟦ unit-net μ s ⟧ˢ 1 σ (λ _ → t) ∣ ≤ 1/[1+ n ]
  est t = ≤-trans (∣∣≤-resp-≈ (sym key) (∣*∣≤ (∣∣≤-nonneg (0≤1/[1+] m)) close))
                  (≤-respˡ-≈ (*-comm C μ) (*1/[1+]-⊗≤ K n C≤K))
    where
    q : A
    q = (0# + (s * t)) + 0#

    q≈ : q ≈ (s * t)
    q≈ = solve 2 (λ s t → (con (+ 0) :+ s :* t) :+ con (+ 0) := s :* t) refl s t

    relu-q : relu q ≈ (s * relu t)
    relu-q = trans (relu-cong q≈) ([c*x]⊔0 (0≤fromℕ (suc m)) t)

    close : ∣ relu q - σ q ∣ ≤ C
    close = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (σ q) (relu q)) (hσ q)

    key : (relu t - ⟦ unit-net μ s ⟧ˢ 1 σ (λ _ → t)) ≈ (μ * (relu q - σ q))
    key =
      trans (solve 2 (λ r v → r :- (con (+ 0) :+ (con (+ 0) :+ v)) := r :- v) refl (relu t) (μ * σ q))
      (sym (trans (*-cong refl (+-cong relu-q refl))
           (trans (solve 4 (λ μ s r v → μ :* (s :* r :- v) := (μ :* s) :* r :- μ :* v)
                           refl μ s (relu t) (σ q))
                  (+-cong (trans (*-cong μs refl) (*-identityˡ (relu t))) refl))))

------------------------------------------------------------------------
-- Leaky ReLU

Leaky : A → Op₁ A → Set _
Leaky α σ = ∀ x → σ x ≈ ((α * x) + ((1# - α) * relu x))

private
  sgn : ℕ → A
  sgn zero    = 1#
  sgn (suc _) = - 1#

leaky-net : A → A → Shallow
leaky-net α κ = record
  { h = 2 ; w = λ j _ → sgn j ; b = λ _ → 0#
  ; c = λ { zero → κ ; (suc _) → α * κ } ; c₀ = 0# }

leaky-approx : ∀ {σ α} (p : (1# - (α * α)) # 0#) → Leaky α σ → ApproxReLU σ
leaky-approx {σ} {α} p hσ R n = leaky-net α κ , λ t _ → est t
  where
  κ : A
  κ = (1# - (α * α)) ⁻¹[ p ]

  κ-inv : (κ * (1# - (α * α))) ≈ 1#
  κ-inv = trans (*-comm κ _) (⁻¹-inverse p)

  est : ∀ t → ∣ relu t - ⟦ leaky-net α κ ⟧ˢ 1 σ (λ _ → t) ∣ ≤ 1/[1+ n ]
  est t = ≈0⇒∣∣≤ (trans (+-cong refl (-‿cong v≈)) (-‿inverseʳ (relu t))) (0≤1/[1+] n)
    where
    r : A
    r = relu t

    q₁ q₂ : A
    q₁ = (0# + (1# * t)) + 0#
    q₂ = (0# + ((- 1#) * t)) + 0#

    q₁≈ : q₁ ≈ t
    q₁≈ = solve 1 (λ t → (con (+ 0) :+ con (+ 1) :* t) :+ con (+ 0) := t) refl t

    q₂≈ : q₂ ≈ (- t)
    q₂≈ = solve 1 (λ t → (con (+ 0) :+ (:- con (+ 1)) :* t) :+ con (+ 0) := :- t) refl t

    r₂ : relu (- t) ≈ (r - t)
    r₂ = [-x]⊔0 t

    σ₁ : σ q₁ ≈ ((α * t) + ((1# - α) * r))
    σ₁ = trans (hσ q₁) (+-cong (*-cong refl q₁≈) (*-cong refl (relu-cong q₁≈)))

    σ₂ : σ q₂ ≈ ((α * (- t)) + ((1# - α) * (r - t)))
    σ₂ = trans (hσ q₂) (+-cong (*-cong refl q₂≈) (*-cong refl (trans (relu-cong q₂≈) r₂)))

    v≈ : ⟦ leaky-net α κ ⟧ˢ 1 σ (λ _ → t) ≈ r
    v≈ =
      trans (solve 2 (λ x y → con (+ 0) :+ ((con (+ 0) :+ x) :+ y) := x :+ y) refl (κ * σ q₁) ((α * κ) * σ q₂))
      (trans (+-cong (*-cong refl σ₁) (*-cong refl σ₂))
      (trans (solve 4 (λ κ α t r → κ :* (α :* t :+ (con (+ 1) :- α) :* r)
                                   :+ (α :* κ) :* (α :* (:- t) :+ (con (+ 1) :- α) :* (r :- t))
                                   := (κ :* (con (+ 1) :- α :* α)) :* r)
                      refl κ α t r)
             (trans (*-cong κ-inv refl) (*-identityˡ r))))

------------------------------------------------------------------------
-- Universality

module _ (σ : Op₁ A) (cσ : Cong σ) (arch : IsArchimedean) where

  relu-like-shallow-1 : ∀ {C} → ReLULike C σ → ∀ l u → Shallow-UAT σ 1 l u
  relu-like-shallow-1 h l u =
    shallow-transfer σ cσ arch (relu-like-approx arch h) 1 l u (relu-uat arch l u)

  relu-like-deep-log : ∀ {C} → ReLULike C σ → ∀ d l u → DeepUAT σ d (suc ⌈log₂ (suc d) ⌉) l u
  relu-like-deep-log h = deep-uat-log σ cσ arch (relu-like-approx arch h)

  leaky-shallow-1 : ∀ {α} (p : (1# - (α * α)) # 0#) → Leaky α σ → ∀ l u → Shallow-UAT σ 1 l u
  leaky-shallow-1 p h l u =
    shallow-transfer σ cσ arch (leaky-approx p h) 1 l u (relu-uat arch l u)

  leaky-deep-log : ∀ {α} (p : (1# - (α * α)) # 0#) → Leaky α σ → ∀ d l u →
                   DeepUAT σ d (suc ⌈log₂ (suc d) ⌉) l u
  leaky-deep-log p h = deep-uat-log σ cσ arch (leaky-approx p h)
