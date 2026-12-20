{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Transfer of ReLU universality to a general activation (UAT.md,
-- phase 7, step 2).
--
--   deep-transfer     ApproxReLU σ (shallow σ-networks approximate relu
--                     on every [−R, R]), Cong σ, Archimedean:
--                     DeepReLU-UAT d D l u → DeepUAT σ d D l u
--   shallow-transfer  ReLU-UAT d l u → Shallow-UAT σ d l u
--   deep-uat-log      DeepUAT σ d (suc ⌈log₂ (suc d)⌉) l u
--   approxReLU        Shallow-UAT σ 1 on every box gives ApproxReLU σ
--
-- Proof.  UAT.Act.Layer turns a ReLU network N into a σ-network tr N of
-- the same depth that computes N with relu replaced by the function
-- ap (an approximant from ApproxReLU).  The error between N and N with
-- ap is bounded layer by layer (err): if the inputs of a layer are
-- within δ, its pre-activations are within ρ δ, with ρ A the sum of the
-- absolute values of all weights (so at least each row's ℓ¹ norm), and
-- relu is nonexpansive; at pre-activations in [−R, R] the approximant
-- adds ε.  The range R is found from the box by the recursion pre: a
-- layer maps inputs bounded by S to pre-activations bounded by
-- ρ A · S + β A, and ap maps those to values bounded by one more.  The
-- total error is (Lip N) δ + (Cst N) ε, so at δ = 0 it is Cst N · ε,
-- made small by choosing ε after N (a natural bound on Cst N, then
-- UAT.Upstream's *1/[1+]-⊗≤).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Transfer
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Nat.Logarithm using (⌈log₂_⌉)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Function.Bundles using (Equivalence)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y)
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]≤1; 1/[1+]-half; bound-ℕ)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-nonneg; Σ-mono<; Σ-∣∣≤; Σ-*ʳ; Σ--)
open import Upstream.Series.Base F L using (Σ-single≤; δ; Σ-δ)
open import Upstream.Field.Abs F L using (≈0⇒∣∣≤; ∣-∣-tri; ∣x⊔u-y⊔u∣≤)
open import Upstream.Field.Properties F using (≤⇒-≤0)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)

open import UAT.Base F L
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ; relu; ReLU-UAT)
open import UAT.Net.Deep F L using (Affine; aff; Deep; out; hid; ⟦_⟧ᵈ; DeepReLU-UAT)
open import UAT.Act.Base F L
open import UAT.Act.Layer F L
open import UAT.ReLU.Box F L using (relu-uat-box-log)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Sizes of weights

-- The sum of the absolute values of all weights, and of all biases.
ρ : ∀ {m k} → Affine m k → A
ρ {m} {k} A′ = Σ[< k ] λ j → Σ[< m ] λ i → ∣ Affine.W A′ j i ∣

β : ∀ {m k} → Affine m k → A
β {k = k} A′ = Σ[< k ] λ j → ∣ Affine.b A′ j ∣

0≤ρ : ∀ {m k} (A′ : Affine m k) → 0# ≤ ρ A′
0≤ρ {m} {k} A′ = Σ-nonneg k (λ j → Σ-nonneg m (λ i → 0≤∣x∣ _))

0≤β : ∀ {m k} (A′ : Affine m k) → 0# ≤ β A′
0≤β {m} {k} A′ = Σ-nonneg k (λ j → 0≤∣x∣ _)

row≤ρ : ∀ {m k} (A′ : Affine m k) j → j ℕ.< k →
        (Σ[< m ] λ i → ∣ Affine.W A′ j i ∣) ≤ ρ A′
row≤ρ {m} {k} A′ j j<k =
  Σ-single≤ {λ j → Σ[< m ] λ i → ∣ Affine.W A′ j i ∣} k j
            (λ j _ → Σ-nonneg m (λ i → 0≤∣x∣ _)) j<k

b≤β : ∀ {m k} (A′ : Affine m k) j → j ℕ.< k → ∣ Affine.b A′ j ∣ ≤ β A′
b≤β {m} {k} A′ j j<k =
  Σ-single≤ {λ j → ∣ Affine.b A′ j ∣} k j (λ j _ → 0≤∣x∣ _) j<k

-- A weighted sum of bounded values.
Σ-bound : ∀ (W v : ℕ → A) m {S} → 0# ≤ S → (∀ i → i ℕ.< m → ∣ v i ∣ ≤ S) →
          ∣ Σ[< m ] (λ i → W i * v i) ∣ ≤ ((Σ[< m ] λ i → ∣ W i ∣) * S)
Σ-bound W v m {S} 0≤S hv =
  ≤-trans (Σ-∣∣≤ (λ i → W i * v i) m)
  (≤-trans (Σ-mono< {λ i → ∣ W i * v i ∣} {λ i → ∣ W i ∣ * S} m
                    (λ i i<m → ≤-respˡ-≈ (sym (∣x*y∣≈∣x∣*∣y∣ (W i) (v i)))
                                         (*-mono-≤ˡ (0≤∣x∣ (W i)) (hv i i<m))))
           (≤-respʳ-≈ (Σ-*ʳ S (λ i → ∣ W i ∣) m) ≤-refl))

aff-bound : ∀ {m k} (A′ : Affine m k) y {S} j → j ℕ.< k → 0# ≤ S →
            (∀ i → i ℕ.< m → ∣ y i ∣ ≤ S) → ∣ aff A′ y j ∣ ≤ ((ρ A′ * S) + β A′)
aff-bound {m} A′ y {S} j j<k 0≤S hy =
  ∣+∣≤ (≤-trans (Σ-bound (Affine.W A′ j) y m 0≤S hy)
                (*-mono-≤-nonneg 0≤S (row≤ρ A′ j j<k)))
       (b≤β A′ j j<k)

aff-lip : ∀ {m k} (A′ : Affine m k) {x y δ} j → j ℕ.< k → 0# ≤ δ → Close m δ x y →
          ∣ aff A′ x j - aff A′ y j ∣ ≤ (ρ A′ * δ)
aff-lip {m} A′ {x} {y} {δ} j j<k 0≤δ cl =
  ∣∣≤-resp-≈ (sym diff)
    (≤-trans (Σ-bound (Affine.W A′ j) (λ i → x i - y i) m 0≤δ cl)
             (*-mono-≤-nonneg 0≤δ (row≤ρ A′ j j<k)))
  where
  diff : (aff A′ x j - aff A′ y j) ≈ (Σ[< m ] λ i → Affine.W A′ j i * (x i - y i))
  diff =
    trans (solve 3 (λ s t b → (s :+ b) :- (t :+ b) := s :- t) refl _ _ _)
    (trans (sym (Σ-- (λ i → Affine.W A′ j i * x i) (λ i → Affine.W A′ j i * y i) m))
           (Σ-cong m (λ i → solve 3 (λ w p q → w :* p :- w :* q := w :* (p :- q)) refl _ _ _)))

------------------------------------------------------------------------
-- ReLU

relu-lip : ∀ {t t′ c} → ∣ t - t′ ∣ ≤ c → ∣ relu t - relu t′ ∣ ≤ c
relu-lip = ∣x⊔u-y⊔u∣≤

relu-abs : ∀ t → ∣ relu t ∣ ≤ ∣ t ∣
relu-abs t = ∣∣≤-intro (⊔-lub (x≤∣x∣ t) (0≤∣x∣ t))
                       (≤-trans (≤-respˡ-≈ (+-identityˡ _) (≤⇒-≤0 (y≤x⊔y t 0#))) (0≤∣x∣ t))

------------------------------------------------------------------------
-- Error propagation

-- The range the pre-activations need to cover, the Lipschitz constant
-- of the network, and the multiplier of the per-unit error.
pre : ∀ {m D n} → Deep m D n → A → A
pre (out A′)   S = 0#
pre (hid A′ N) S = (((ρ A′ * S) + β A′)) + pre N (((ρ A′ * S) + β A′) + 1#)

Lip Cst : ∀ {m D n} → Deep m D n → A
Lip (out A′)   = ρ A′
Lip (hid A′ N) = Lip N * ρ A′
Cst (out A′)   = 0#
Cst (hid A′ N) = Lip N + Cst N

0≤P : ∀ {m k} (A′ : Affine m k) {S} → 0# ≤ S → 0# ≤ ((ρ A′ * S) + β A′)
0≤P A′ 0≤S = 0≤+0≤ (0≤*0≤ (0≤ρ A′) 0≤S) (0≤β A′)

0≤1 : 0# ≤ 1#
0≤1 = ≤-trans (0≤1/[1+] 0) (1/[1+]≤1 0)

0≤pre : ∀ {m D n} (N : Deep m D n) {S} → 0# ≤ S → 0# ≤ pre N S
0≤pre (out A′)   0≤S = ≤-refl
0≤pre (hid A′ N) 0≤S =
  0≤+0≤ (0≤P A′ 0≤S) (0≤pre N (0≤+0≤ (0≤P A′ 0≤S) 0≤1))

x≤x+y : ∀ {x y} → 0# ≤ y → x ≤ (x + y)
x≤x+y {x} 0≤y = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤y)

y≤x+y : ∀ {x y} → 0# ≤ x → y ≤ (x + y)
y≤x+y {x} {y} 0≤x = ≤-respˡ-≈ (+-identityˡ y) (+-mono-≤ y 0≤x)

-- N with relu replaced by ap is within Lip N · δ + Cst N · ε of N.
module Err (ap : A → A) (R ε : A) (0≤ε : 0# ≤ ε) (ε≤1 : ε ≤ 1#)
           (hap : ∀ t → ∣ t ∣ ≤ R → ∣ relu t - ap t ∣ ≤ ε) where

  err : ∀ {m D n} (N : Deep m D n) {x y S δ} → 0# ≤ S → 0# ≤ δ →
        (∀ i → i ℕ.< m → ∣ y i ∣ ≤ S) → pre N S ≤ R → Close m δ x y →
        Close n ((Lip N * δ) + (Cst N * ε)) (⟦ N ⟧ᵈ x) (⟦ N ⟧ᵈ⟨ ap ⟩ y)
  err (out A′) {δ = δ} 0≤S 0≤δ hy preR cl j j<n =
    ≤-respʳ-≈ (sym (trans (+-cong refl (zeroˡ ε)) (+-identityʳ _)))
              (aff-lip A′ j j<n 0≤δ cl)
  err (hid {k = k} A′ N) {x} {y} {S} {δ} 0≤S 0≤δ hy preR cl =
    λ i i<n → ≤-respʳ-≈ conv (ih i i<n)
    where
    P : A
    P = (ρ A′ * S) + β A′

    0≤P′ : 0# ≤ P
    0≤P′ = 0≤P A′ 0≤S

    0≤pre′ : 0# ≤ pre N (P + 1#)
    0≤pre′ = 0≤pre N (0≤+0≤ 0≤P′ 0≤1)

    P≤R : P ≤ R
    P≤R = ≤-trans (x≤x+y 0≤pre′) preR

    pre′≤R : pre N (P + 1#) ≤ R
    pre′≤R = ≤-trans (y≤x+y 0≤P′) preR

    yP : ∀ j → j ℕ.< k → ∣ aff A′ y j ∣ ≤ P
    yP j j<k = aff-bound A′ y j j<k 0≤S hy

    close′ : Close k ((ρ A′ * δ) + ε) (λ j → relu (aff A′ x j)) (λ j → ap (aff A′ y j))
    close′ j j<k =
      ∣-∣-tri (relu-lip (aff-lip A′ j j<k 0≤δ cl))
              (hap (aff A′ y j) (≤-trans (yP j j<k) P≤R))

    bound′ : ∀ j → j ℕ.< k → ∣ ap (aff A′ y j) ∣ ≤ (P + 1#)
    bound′ j j<k =
      ∣∣≤-resp-≈ (x-0 (ap t))
        (≤-trans (∣-∣-tri {ap t} {relu t} {0#}
                    (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (relu t) (ap t)) (hap t (≤-trans (yP j j<k) P≤R)))
                    (∣∣≤-resp-≈ (sym (x-0 (relu t)))
                       (≤-trans (relu-abs t) (yP j j<k))))
                 (≤-respʳ-≈ (+-comm 1# P) (+-mono-≤-≤ ε≤1 (≤-refl {P}))))
      where
      t : A
      t = aff A′ y j
      x-0 : ∀ z → (z - 0#) ≈ z
      x-0 z = solve 1 (λ z → z :- con (+ 0) := z) refl z

    ih : Close _ ((Lip N * ((ρ A′ * δ) + ε)) + (Cst N * ε))
               (⟦ N ⟧ᵈ (λ j → relu (aff A′ x j))) (⟦ N ⟧ᵈ⟨ ap ⟩ (λ j → ap (aff A′ y j)))
    ih = err N (0≤+0≤ 0≤P′ 0≤1) (0≤+0≤ (0≤*0≤ (0≤ρ A′) 0≤δ) 0≤ε) bound′ pre′≤R close′

    conv : ((Lip N * ((ρ A′ * δ) + ε)) + (Cst N * ε)) ≈ (((Lip N * ρ A′) * δ) + ((Lip N + Cst N) * ε))
    conv = solve 5 (λ l r d e c → l :* (r :* d :+ e) :+ c :* e := (l :* r) :* d :+ (l :+ c) :* e)
                   refl (Lip N) (ρ A′) δ ε (Cst N)

------------------------------------------------------------------------
-- Boxes

box-bound : ∀ d (l u x : Point) → _∈ᴮ[_,_] {d} x l u → ∀ i → i ℕ.< d →
            ∣ x i ∣ ≤ (Σ[< d ] λ i → ∣ l i ∣ + ∣ u i ∣)
box-bound d l u x x∈ i i<d =
  ≤-trans (∣∣≤-intro upper lower)
          (Σ-single≤ {λ i → ∣ l i ∣ + ∣ u i ∣} d i (λ i _ → 0≤+0≤ (0≤∣x∣ _) (0≤∣x∣ _)) i<d)
  where
  open _∈[_,_] (x∈ i i<d)

  upper : x i ≤ (∣ l i ∣ + ∣ u i ∣)
  upper = ≤-trans hi (≤-trans (x≤∣x∣ (u i))
            (≤-respˡ-≈ (+-identityˡ _) (+-mono-≤ ∣ u i ∣ (0≤∣x∣ (l i)))))

  lower : (- x i) ≤ (∣ l i ∣ + ∣ u i ∣)
  lower = ≤-trans (-‿anti-≤ lo) (≤-trans (∣∣≤-upper (≤-refl {∣ l i ∣}))
            (≤-respˡ-≈ (+-identityʳ _) (+-mono-≤ˡ ∣ l i ∣ (0≤∣x∣ (u i)))))

0≤box : ∀ d (l u : Point) → 0# ≤ (Σ[< d ] λ i → ∣ l i ∣ + ∣ u i ∣)
0≤box d l u = Σ-nonneg d (λ i → 0≤+0≤ (0≤∣x∣ _) (0≤∣x∣ _))

-- The identity map.
idAff : ∀ d → Affine d d
idAff d = record { W = δ ; b = λ _ → 0# }

aff-id : ∀ d (x : Point) j → j ℕ.< d → aff (idAff d) x j ≈ x j
aff-id d x j j<d = trans (+-cong (Σ-δ d j x j<d) refl) (+-identityʳ _)

------------------------------------------------------------------------
-- The theorem

module _ (σ : Op₁ A) (cσ : Cong σ) (arch : IsArchimedean) (apx : ApproxReLU σ) where

  deep-transfer : ∀ d D l u → DeepReLU-UAT d D l u → DeepUAT σ d D l u
  deep-transfer d D l u U f uc n = T , within
    where
    n′ : ℕ
    n′ = n ⊗ 1

    N : Deep d D 1
    N = proj₁ (U f uc n′)

    S : A
    S = Σ[< d ] λ i → ∣ l i ∣ + ∣ u i ∣

    R K : ℕ
    R = proj₁ (bound-ℕ arch (pre N S))
    K = proj₁ (bound-ℕ arch (Cst N))

    preR : pre N S ≤ fromℕ R
    preR = proj₂ (bound-ℕ arch (pre N S))

    CstK : Cst N ≤ fromℕ K
    CstK = proj₂ (bound-ℕ arch (Cst N))

    m : ℕ
    m = n′ ⊗ K

    S₁ : Shallow
    S₁ = proj₁ (apx R m)

    hap : ∀ t → ∣ t ∣ ≤ fromℕ R → ∣ relu t - ap σ cσ S₁ t ∣ ≤ 1/[1+ m ]
    hap = proj₂ (apx R m)

    open Err (ap σ cσ S₁) (fromℕ R) (1/[1+ m ]) (0≤1/[1+] m) (1/[1+]≤1 m) hap

    T : Deep d D 1
    T = tr σ cσ S₁ (idAff d) N

    within : Within d n l u f (λ x → ⟦ T ⟧ᵈ⟨ σ ⟩ x 0)
    within x x∈ =
      ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym eq)))
        (≤-respʳ-≈ (1/[1+]-half n)
          (∣-∣-tri (proj₂ (U f uc n′) x x∈) (≤-trans (err-bound) (*1/[1+]-⊗≤ K n′ CstK))))
      where
      -- the σ-network is N with ap
      eq : ⟦ T ⟧ᵈ⟨ σ ⟩ x 0 ≈ ⟦ N ⟧ᵈ⟨ ap σ cσ S₁ ⟩ x 0
      eq = trans (tr-sem σ cσ S₁ (idAff d) N x 0)
                 (⟦⟧ᵈ⟨⟩-cong (ap-cong σ cσ S₁) N (λ i i<d → aff-id d x i i<d) 0)

      hx : ∀ i → i ℕ.< d → ∣ x i ∣ ≤ S
      hx = box-bound d l u x x∈

      same : Close d 0# x x
      same i _ = ≈0⇒∣∣≤ (-‿inverseʳ _) ≤-refl

      raw : ∣ ⟦ N ⟧ᵈ x 0 - ⟦ N ⟧ᵈ⟨ ap σ cσ S₁ ⟩ x 0 ∣ ≤ ((Lip N * 0#) + (Cst N * 1/[1+ m ]))
      raw = err N (0≤box d l u) ≤-refl hx preR same 0 (s≤s z≤n)

      err-bound : ∣ ⟦ N ⟧ᵈ x 0 - ⟦ N ⟧ᵈ⟨ ap σ cσ S₁ ⟩ x 0 ∣ ≤ (Cst N * 1/[1+ m ])
      err-bound = ≤-respʳ-≈ (trans (+-cong (zeroʳ (Lip N)) refl) (+-identityˡ _)) raw

  shallow-transfer : ∀ d l u → ReLU-UAT d l u → Shallow-UAT σ d l u
  shallow-transfer d l u U =
    DeepUAT⇒Shallow-UAT (deep-transfer d 1 l u (DeepUAT⇒DeepReLU (Shallow-UAT⇒DeepUAT U)))

  deep-uat-log : ∀ d l u → DeepUAT σ d (suc ⌈log₂ (suc d) ⌉) l u
  deep-uat-log d l u = deep-transfer d (suc ⌈log₂ (suc d) ⌉) l u (relu-uat-box-log arch d l u)

------------------------------------------------------------------------
-- Shallow σ-networks universal on every interval: ApproxReLU

approxReLU : ∀ σ → (∀ l u → Shallow-UAT σ 1 l u) → ApproxReLU σ
approxReLU σ U R n = N , est′
  where
  l u : Point
  l _ = - fromℕ R
  u _ = fromℕ R

  uc : IsUniformlyContinuousᴮ 1 l u (λ x → relu (x 0))
  uc = record
    { ω   = λ n → n
    ; est = λ n x y _ _ cl → relu-lip (cl 0 (s≤s z≤n))
    }

  N : Shallow
  N = proj₁ (U l u (λ x → relu (x 0)) uc n)

  est′ : ∀ t → ∣ t ∣ ≤ fromℕ R → ∣ relu t - ⟦ N ⟧ˢ 1 σ (λ _ → t) ∣ ≤ 1/[1+ n ]
  est′ t t≤R = proj₂ (U l u (λ x → relu (x 0)) uc n) (λ _ → t) box
    where
    box : _∈ᴮ[_,_] {1} (λ _ → t) l u
    box zero    _       = mk∈ (≤-respʳ-≈ (-‿involutive t) (-‿anti-≤ (∣∣≤-upper t≤R))) (∣∣≤-lower t≤R)
    box (suc i) (s≤s ())
