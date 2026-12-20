{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Series.Base (UPSTREAM.md).
-- Same parameters as the target module.
--
--   Σ-swap         finite double sums commute
--   Σ-cut-length   the cells [T k, T (k+1)) of a monotone grid T that
--                  covers [a, b] split its length: the lengths of the
--                  cuts [a, b) ∩ [T k, T (k+1)) add up to (b − a) ⊔ 0
--   Σ-0*           Σᵢ 0 · x i ≈ 0
--   δ, Σ-δ         the Kronecker delta: Σⱼ<m δ i j · x j ≈ x i for i < m
--   δ-refl, δ-≢    δ i i ≈ 1, and δ i j ≈ 0 for i ≢ j
--   Σ-single≤      one term of a sum of nonnegative terms is at most the sum
--   0<Σ⇒0<         0 < Σᵢ<n f i → some i < n has 0 < f i
--   Σ-const        Σᵢ<m c ≈ m · c
--   Σ-bound-const  ∣ Σᵢ<m e i ∣ ≤ m · c when every ∣ e i ∣ ≤ c
--   Π[<_]_         finite products, first factor first:
--                  Π[< n ] g = g 0 · (g 1 · (⋯ · g (n − 1)))
--   Π-cong<, Π-cong, Π-1, Π-*, Π-swap, Π-nonneg, Π-zero
--   Π-δ            Πⱼ<n (1 + δ k j · (a j − 1)) ≈ a k for k < n: the
--                  factor a k alone, the others 1
--   Π-fiber        Πᵢ<n G i (g i) ≈ Πⱼ<m Πᵢ<n (1 + δ (g i) j · (G i j − 1))
--                  for g i < m: the factors grouped by the value of g
--   Π-∣∣≤          ∣ Πᵢ a i ∣ ≤ Bⁿ when every ∣ a i ∣ ≤ B
--   Π-lip          ∣ Πᵢ a i − Πᵢ b i ∣ ≤ n·δ·Bⁿ when ∣ a i ∣, ∣ b i ∣ ≤ B,
--                  1 ≤ B and ∣ a i − b i ∣ ≤ δ
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Series.Base
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product.Base using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; _≢_)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (⊔-cong; x⊓y≤x)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-zero; Σ-+; Σ-cong; Σ-telescope; Σ-split; Σ-mono<; Σ-∣∣≤)
open import Data.Real.Abstract.Archimedean F using (fromℕ; fromℕ-zero)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; 0≤*0≤; ∣*∣≤; ∣+∣≤; ∣∣≤-resp-≈; ∣∣≤-nonneg; 0≤bound; *-mono-≤ˡ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; *-mono-≤-nonneg)
open import Upstream.Field.Properties F using (≤⇒-≤0; 0<+⇒0<⊎0<)
open import Upstream.Field.Lattice F L using (cut-⊔0)
open import Upstream.Lattice.Properties L using (x≤y⇒x⊔y≈y; y≤x⇒x⊓y≈y)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

Σ-swap : ∀ (f : ℕ → ℕ → A) m n →
         (Σ[< m ] λ i → Σ[< n ] f i) ≈ (Σ[< n ] λ j → Σ[< m ] λ i → f i j)
Σ-swap f zero    n = sym (Σ-zero n)
Σ-swap f (suc m) n =
  trans (+-cong (Σ-swap f m n) refl) (sym (Σ-+ (λ j → Σ[< m ] λ i → f i j) (f m) n))

Σ-cut-length : ∀ (T : ℕ → A) n {a b} → (∀ k → T k ≤ T (suc k)) → T 0 ≤ a → b ≤ T n →
               (Σ[< n ] λ k → ((b ⊓ T (suc k)) - (a ⊔ T k)) ⊔ 0#) ≈ ((b - a) ⊔ 0#)
Σ-cut-length T n {a} {b} mono T0≤a b≤Tn =
  trans (Σ-cong n (λ k → cut-⊔0 (mono k) a b))
  (trans (Σ-telescope (λ k → G (T k)) n)
  (trans (+-cong Gn (-‿cong G0))
         (solve 1 (λ q → q :- con (+ 0) := q) refl ((b - a) ⊔ 0#))))
  where
  G : A → A
  G x = ((x ⊓ b) - a) ⊔ 0#

  Gn : G (T n) ≈ ((b - a) ⊔ 0#)
  Gn = ⊔-cong (+-cong (y≤x⇒x⊓y≈y b≤Tn) refl) refl

  G0 : G (T 0) ≈ 0#
  G0 = x≤y⇒x⊔y≈y (≤⇒-≤0 (≤-trans (x⊓y≤x (T 0) b) T0≤a))

Σ-0* : ∀ m (x : ℕ → A) → (Σ[< m ] λ i → 0# * x i) ≈ 0#
Σ-0* m x = trans (Σ-cong m (λ i → zeroˡ (x i))) (Σ-zero m)

-- The Kronecker delta: δ i selects coordinate i.
δ : ℕ → ℕ → A
δ zero    zero    = 1#
δ zero    (suc j) = 0#
δ (suc i) zero    = 0#
δ (suc i) (suc j) = δ i j

Σ-δ : ∀ m i (x : ℕ → A) → i ℕ.< m → (Σ[< m ] λ j → δ i j * x j) ≈ x i
Σ-δ (suc m) zero    x _ =
  trans (Σ-split (λ j → δ 0 j * x j) 1 m)
  (trans (+-cong (trans (+-identityˡ _) (*-identityˡ (x 0))) (Σ-0* m (λ j → x (suc j))))
         (+-identityʳ (x 0)))
Σ-δ (suc m) (suc i) x (s≤s i<m) =
  trans (Σ-split (λ j → δ (suc i) j * x j) 1 m)
  (trans (+-cong (trans (+-identityˡ _) (zeroˡ (x 0))) (Σ-δ m i (λ j → x (suc j)) i<m))
         (+-identityˡ (x (suc i))))

δ-refl : ∀ i → δ i i ≈ 1#
δ-refl zero    = refl
δ-refl (suc i) = δ-refl i

δ-≢ : ∀ {i j} → i ≢ j → δ i j ≈ 0#
δ-≢ {zero}  {zero}  i≢j = ⊥-elim (i≢j ≡.refl)
δ-≢ {zero}  {suc j} _   = refl
δ-≢ {suc i} {zero}  _   = refl
δ-≢ {suc i} {suc j} i≢j = δ-≢ (λ e → i≢j (≡.cong suc e))

------------------------------------------------------------------------
-- One term of a sum of nonnegative terms

Σ-single≤ : ∀ {f} n i → (∀ j → j ℕ.< n → 0# ≤ f j) → i ℕ.< n → f i ≤ (Σ[< n ] f)
Σ-single≤ {f} (suc n) i nn i<sn = case (ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-pred i<sn))
  where
  nn′ : ∀ j → j ℕ.< n → 0# ≤ f j
  nn′ j j<n = nn j (ℕP.m≤n⇒m≤1+n j<n)

  0≤Σ : 0# ≤ (Σ[< n ] f)
  0≤Σ = ≤-respˡ-≈ (Σ-zero n) (Σ-mono< n nn′)

  case : i ℕ.< n ⊎ i ≡ n → f i ≤ (Σ[< suc n ] f)
  case (inj₁ i<n)    = ≤-trans (Σ-single≤ n i nn′ i<n)
                         (≤-respˡ-≈ (+-identityʳ _) (+-mono-≤ˡ′ (nn n (ℕP.n<1+n n))))
    where
    +-mono-≤ˡ′ : ∀ {y} → 0# ≤ y → ((Σ[< n ] f) + 0#) ≤ ((Σ[< n ] f) + y)
    +-mono-≤ˡ′ {y} 0≤y = ≤-respˡ-≈ (+-comm 0# _) (≤-respʳ-≈ (+-comm y _) (+-mono-≤ (Σ[< n ] f) 0≤y))
  case (inj₂ ≡.refl) = ≤-respˡ-≈ (+-identityˡ (f n)) (+-mono-≤ (f n) 0≤Σ)

------------------------------------------------------------------------
-- Sums of bounded terms

Σ-const : ∀ m c → (Σ[< m ] λ _ → c) ≈ (fromℕ m * c)
Σ-const zero    c = trans (sym (zeroˡ c)) (*-cong (sym fromℕ-zero) refl)
Σ-const (suc m) c =
  trans (+-cong (Σ-const m c) refl)
        (solve 2 (λ f c → f :* c :+ c := (con (+ 1) :+ f) :* c) refl (fromℕ m) c)

Σ-bound-const : ∀ {e c} m → (∀ i → i ℕ.< m → ∣ e i ∣ ≤ c) → ∣ Σ[< m ] e ∣ ≤ (fromℕ m * c)
Σ-bound-const {e} {c} m h =
  ≤-trans (Σ-∣∣≤ e m)
  (≤-respʳ-≈ (Σ-const m c)
             (Σ-mono< {λ i → ∣ e i ∣} {λ _ → c} m h))

------------------------------------------------------------------------
-- Finite products

infix 5 Π[<_]_

Π[<_]_ : ℕ → (ℕ → A) → A
Π[< zero ] g  = 1#
Π[< suc n ] g = g 0 * (Π[< n ] λ i → g (suc i))

Π-cong< : ∀ {f g} n → (∀ i → i ℕ.< n → f i ≈ g i) → (Π[< n ] f) ≈ (Π[< n ] g)
Π-cong< zero    eq = refl
Π-cong< (suc n) eq = *-cong (eq 0 (s≤s z≤n)) (Π-cong< n (λ i i<n → eq (suc i) (s≤s i<n)))

Π-cong : ∀ {f g} n → (∀ i → f i ≈ g i) → (Π[< n ] f) ≈ (Π[< n ] g)
Π-cong n eq = Π-cong< n (λ i _ → eq i)

Π-1 : ∀ n → (Π[< n ] (λ _ → 1#)) ≈ 1#
Π-1 zero    = refl
Π-1 (suc n) = trans (*-cong refl (Π-1 n)) (*-identityˡ 1#)

Π-* : ∀ f g n → (Π[< n ] (λ i → f i * g i)) ≈ ((Π[< n ] f) * (Π[< n ] g))
Π-* f g zero    = sym (*-identityˡ 1#)
Π-* f g (suc n) =
  trans (*-cong refl (Π-* (λ i → f (suc i)) (λ i → g (suc i)) n))
        (solve 4 (λ a b p q → (a :* b) :* (p :* q) := (a :* p) :* (b :* q)) refl
               (f 0) (g 0) (Π[< n ] λ i → f (suc i)) (Π[< n ] λ i → g (suc i)))

Π-swap : ∀ (f : ℕ → ℕ → A) m n →
         (Π[< m ] λ i → Π[< n ] f i) ≈ (Π[< n ] λ j → Π[< m ] λ i → f i j)
Π-swap f zero    n = sym (Π-1 n)
Π-swap f (suc m) n =
  trans (*-cong refl (Π-swap (λ i → f (suc i)) m n))
        (sym (Π-* (f 0) (λ j → Π[< m ] λ i → f (suc i) j) n))

Π-nonneg : ∀ {f} n → (∀ i → i ℕ.< n → 0# ≤ f i) → 0# ≤ (Π[< n ] f)
Π-nonneg zero    _  = <⇒≤ 0<1
Π-nonneg (suc n) nn = 0≤*0≤ (nn 0 (s≤s z≤n)) (Π-nonneg n (λ i i<n → nn (suc i) (s≤s i<n)))

Π-zero : ∀ {f} n k → k ℕ.< n → f k ≈ 0# → (Π[< n ] f) ≈ 0#
Π-zero (suc n) zero    _         fk≈0 = trans (*-cong fk≈0 refl) (zeroˡ _)
Π-zero (suc n) (suc k) (s≤s k<n) fk≈0 = trans (*-cong refl (Π-zero n k k<n fk≈0)) (zeroʳ _)

Π-δ : ∀ n k (a : ℕ → A) → k ℕ.< n → (Π[< n ] λ j → 1# + (δ k j * (a j - 1#))) ≈ a k
Π-δ (suc n) zero    a _ =
  trans (*-cong (solve 1 (λ x → con (+ 1) :+ (con (+ 1) :* (x :- con (+ 1))) := x) refl (a 0))
                (trans (Π-cong n (λ j → one (a (suc j)))) (Π-1 n)))
        (*-identityʳ (a 0))
  where
  one : ∀ x → (1# + (0# * (x - 1#))) ≈ 1#
  one x = solve 1 (λ x → con (+ 1) :+ (con (+ 0) :* (x :- con (+ 1))) := con (+ 1)) refl x
Π-δ (suc n) (suc k) a (s≤s k<n) =
  trans (*-cong (solve 1 (λ x → con (+ 1) :+ (con (+ 0) :* (x :- con (+ 1))) := con (+ 1)) refl (a 0))
                (Π-δ n k (λ j → a (suc j)) k<n))
        (*-identityˡ (a (suc k)))

Π-fiber : ∀ n m (g : ℕ → ℕ) (G : ℕ → ℕ → A) → (∀ i → i ℕ.< n → g i ℕ.< m) →
          (Π[< n ] λ i → G i (g i)) ≈ (Π[< m ] λ j → Π[< n ] λ i → 1# + (δ (g i) j * (G i j - 1#)))
Π-fiber n m g G g< =
  trans (Π-cong< n (λ i i<n → sym (Π-δ m (g i) (G i) (g< i i<n))))
        (Π-swap (λ i j → 1# + (δ (g i) j * (G i j - 1#))) n m)

------------------------------------------------------------------------
-- Products are Lipschitz on bounded families

Π-∣∣≤ : ∀ n {a B} → (∀ i → i ℕ.< n → ∣ a i ∣ ≤ B) → ∣ Π[< n ] a ∣ ≤ (Π[< n ] λ _ → B)
Π-∣∣≤ zero    _  = ∣∣≤-nonneg (<⇒≤ 0<1)
Π-∣∣≤ (suc n) ha = ∣*∣≤ (ha 0 (s≤s z≤n)) (Π-∣∣≤ n (λ i i<n → ha (suc i) (s≤s i<n)))

-- a₀·P − b₀·Q = (a₀ − b₀)·P + b₀·(P − Q); the first term is at most
-- δ·Bⁿ ≤ δ·Bⁿ⁺¹, since 1 ≤ B.
Π-lip : ∀ n {a b B δ} → 1# ≤ B → (∀ i → i ℕ.< n → ∣ a i ∣ ≤ B) → (∀ i → i ℕ.< n → ∣ b i ∣ ≤ B) →
        (∀ i → i ℕ.< n → ∣ a i - b i ∣ ≤ δ) →
        ∣ (Π[< n ] a) - (Π[< n ] b) ∣ ≤ ((Σ[< n ] λ _ → δ) * (Π[< n ] λ _ → B))
Π-lip zero    _   _  _  _  =
  ≤-respʳ-≈ (sym (zeroˡ 1#)) (∣∣≤-resp-≈ (sym (-‿inverseʳ 1#)) (∣∣≤-nonneg ≤-refl))
Π-lip (suc n) {a} {b} {B} {δ} 1≤B ha hb hd =
  ∣∣≤-resp-≈ split
    (≤-trans (∣+∣≤ (∣*∣≤ (hd 0 (s≤s z≤n)) (Π-∣∣≤ n (λ i i<n → ha (suc i) (s≤s i<n))))
                   (∣*∣≤ (hb 0 (s≤s z≤n)) (Π-lip n 1≤B (λ i i<n → ha (suc i) (s≤s i<n))
                                                      (λ i i<n → hb (suc i) (s≤s i<n))
                                                      (λ i i<n → hd (suc i) (s≤s i<n)))))
    (≤-trans (+-mono-≤ _ δP≤)
             (≤-reflexive (solve 4 (λ δ B P S → (B :* (δ :* P)) :+ (B :* (S :* P)) := (S :+ δ) :* (B :* P))
                                   refl δ B Bⁿ (Σ[< n ] λ _ → δ)))))
  where
  P = Π[< n ] λ i → a (suc i)
  Q = Π[< n ] λ i → b (suc i)
  Bⁿ = Π[< n ] λ _ → B

  0≤B : 0# ≤ B
  0≤B = ≤-trans (<⇒≤ 0<1) 1≤B

  split : (((a 0 - b 0) * P) + (b 0 * (P - Q))) ≈ ((a 0 * P) - (b 0 * Q))
  split = solve 4 (λ a b p q → ((a :- b) :* p) :+ (b :* (p :- q)) := (a :* p) :- (b :* q))
                  refl (a 0) (b 0) P Q

  δP≤ : (δ * Bⁿ) ≤ (B * (δ * Bⁿ))
  δP≤ = ≤-respˡ-≈ (*-identityˡ _)
          (*-mono-≤-nonneg (0≤*0≤ (0≤bound (hd 0 (s≤s z≤n))) (Π-nonneg n (λ _ _ → 0≤B))) 1≤B)


0<Σ⇒0< : ∀ f n → 0# < (Σ[< n ] f) → Σ[ j ∈ ℕ ] (j ℕ.< n × 0# < f j)
0<Σ⇒0< f zero    p = ⊥-elim (irrefl refl p)
0<Σ⇒0< f (suc n) p =
  [ (λ q → let r = 0<Σ⇒0< f n q in proj₁ r , ℕP.m<n⇒m<1+n (proj₁ (proj₂ r)) , proj₂ (proj₂ r))
  , (λ q → n , ℕP.n<1+n n , q) ]′ (0<+⇒0<⊎0< p)
