{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sums over families of indices (UAT.md, phase 4, step 5).
--
--   IsSum D S      S sums functions on an index set X: congruent on the
--                  indices in D, linear, monotone, and ∣ S f ∣ ≤ S ∣ f ∣
--   Σᶠ x₀ S n F    F summed over the families v : ℕ → X whose first n
--                  entries are indices of S, one entry at a time (as
--                  UAT.PL.Lattice's Σᵛ, which is Σᶠ over Σ[< K ])
--   isSumᶠ         Σᶠ x₀ S n is again a sum, over the families in D
--   Σ-Π            the sum over families of a product is the product of
--                  the sums: Σᵥ Πᵢ G i (v i) ≈ Πᵢ S (G i)
--   Σᶠ-swap        Σᶠ commutes with any sum that S commutes with
--   Σᶠ-single≤     one term of a nonnegative sum is at most the sum
--   δ-perm, Σ-perm for a permutation σ of [N], δ (σ i) j ≈ δ (σ⁻¹ j) i,
--                  and Σᵢ<N F (σ i) ≈ Σᵢ<N F i
--
-- Uses: subsets of [N] (Σᶠ over Σ[< 2 ]), maps [N] → [N] (over Σ[< N ])
-- and N-tuples of grid vertices (over the vertex sum) in UAT.Poly.Ryser,
-- UAT.PL.Product and UAT.SetD.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Series
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
import Data.Nat.Properties as ℕP

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-*ˡ; Σ-*ʳ; Σ-+; Σ-mono<; Σ-∣∣≤)
open import Upstream.Series.Base F L using (Σ-swap; Σ-single≤; Π[<_]_; δ; δ-refl; δ-≢; Σ-δ)

open import UAT.Base F L using (IsPerm)

open import UAT.Family using (_∷ᶠ_)
open import UAT.PL.Lattice F L using (Σᵛ)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Sums

record IsSum {x} {X : Set x} (D : X → Set) (S : (X → A) → A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃ ⊔ˡ x) where
  field
    cong< : ∀ {f g} → (∀ w → D w → f w ≈ g w) → S f ≈ S g
    *ˡ    : ∀ c f → S (λ w → c * f w) ≈ (c * S f)
    plus  : ∀ f g → S (λ w → f w + g w) ≈ (S f + S g)
    mono< : ∀ {f g} → (∀ w → D w → f w ≤ g w) → S f ≤ S g
    ∣∣≤   : ∀ f → ∣ S f ∣ ≤ S (λ w → ∣ f w ∣)

  cong : ∀ {f g} → (∀ w → f w ≈ g w) → S f ≈ S g
  cong eq = cong< (λ w _ → eq w)

  mono : ∀ {f g} → (∀ w → f w ≤ g w) → S f ≤ S g
  mono le = mono< (λ w _ → le w)

  *ʳ : ∀ c f → S (λ w → f w * c) ≈ (S f * c)
  *ʳ c f = trans (cong (λ w → *-comm (f w) c)) (trans (*ˡ c f) (*-comm c (S f)))

  minus : ∀ f g → S (λ w → f w - g w) ≈ (S f - S g)
  minus f g =
    trans (cong (λ w → +-cong refl (solve 1 (λ y → :- y := (:- con (+ 1)) :* y) refl (g w))))
    (trans (plus f (λ w → (- 1#) * g w))
    (+-cong refl (trans (*ˡ (- 1#) g) (solve 1 (λ y → (:- con (+ 1)) :* y := :- y) refl (S g)))))

  zero′ : S (λ _ → 0#) ≈ 0#
  zero′ = trans (cong (λ _ → sym (zeroˡ 0#))) (trans (*ˡ 0# (λ _ → 0#)) (zeroˡ _))

  nonneg< : ∀ {f} → (∀ w → D w → 0# ≤ f w) → 0# ≤ S f
  nonneg< nn = ≤-respˡ-≈ zero′ (mono< nn)

-- S and T commute.
Swap : ∀ {x y} {X : Set x} {Y : Set y} → ((X → A) → A) → ((Y → A) → A) → Set (a ⊔ˡ ℓ ⊔ˡ x ⊔ˡ y)
Swap {X = X} {Y} S T = ∀ (F : X → Y → A) → S (λ v → T (F v)) ≈ T (λ w → S (λ v → F v w))

Swap-sym : ∀ {x y} {X : Set x} {Y : Set y} {S : (X → A) → A} {T : (Y → A) → A} →
           Swap S T → Swap T S
Swap-sym sw F = sym (sw (λ v w → F w v))

------------------------------------------------------------------------
-- Finite sums Σ[< K ]

isSumΣ : ∀ K → IsSum (λ k → k ℕ.< K) (λ f → Σ[< K ] f)
isSumΣ K = record
  { cong< = Σ-cong< K
  ; *ˡ    = λ c f → Σ-*ˡ c f K
  ; plus  = λ f g → Σ-+ f g K
  ; mono< = Σ-mono< K
  ; ∣∣≤   = λ f → Σ-∣∣≤ f K
  }

swapΣ : ∀ m n → Swap (λ f → Σ[< m ] f) (λ f → Σ[< n ] f)
swapΣ m n F = Σ-swap F m n

------------------------------------------------------------------------
-- Sums over families

module _ {x} {X : Set x} (x₀ : X) (S : (X → A) → A) where

  Σᶠ : ℕ → ((ℕ → X) → A) → A
  Σᶠ zero    G = G (λ _ → x₀)
  Σᶠ (suc n) G = S (λ w → Σᶠ n (λ v → G (w ∷ᶠ v)))

  -- The families that Σᶠ n sums over, by their first n entries.
  Domᶠ : (X → Set) → ℕ → (ℕ → X) → Set
  Domᶠ D n v = ∀ i → i ℕ.< n → D (v i)

  -- v with its entries from n on set to x₀: the family Σᶠ n reaches.
  norm : ℕ → (ℕ → X) → ℕ → X
  norm zero    v = λ _ → x₀
  norm (suc n) v = v 0 ∷ᶠ norm n (λ i → v (suc i))

  norm-< : ∀ n v i → i ℕ.< n → norm n v i ≡ v i
  norm-< (suc n) v zero    _         = ≡.refl
  norm-< (suc n) v (suc i) (s≤s i<n) = norm-< n (λ i → v (suc i)) i i<n

  module _ {D : X → Set} (isS : IsSum D S) where

    private
      module S = IsSum isS

      ∷-dom : ∀ {n w v} → D w → Domᶠ D n v → Domᶠ D (suc n) (w ∷ᶠ v)
      ∷-dom Dw Dv zero    _         = Dw
      ∷-dom Dw Dv (suc i) (s≤s i<n) = Dv i i<n

    isSumᶠ : ∀ n → IsSum (Domᶠ D n) (Σᶠ n)
    isSumᶠ zero = record
      { cong< = λ eq → eq _ (λ i ())
      ; *ˡ    = λ c f → refl
      ; plus  = λ f g → refl
      ; mono< = λ le → le _ (λ i ())
      ; ∣∣≤   = λ f → ≤-refl
      }
    isSumᶠ (suc n) = record
      { cong< = λ eq → S.cong< (λ w Dw → IH.cong< (λ v Dv → eq (w ∷ᶠ v) (∷-dom Dw Dv)))
      ; *ˡ    = λ c f → trans (S.cong (λ w → IH.*ˡ c (λ v → f (w ∷ᶠ v)))) (S.*ˡ c _)
      ; plus  = λ f g → trans (S.cong (λ w → IH.plus (λ v → f (w ∷ᶠ v)) (λ v → g (w ∷ᶠ v)))) (S.plus _ _)
      ; mono< = λ le → S.mono< (λ w Dw → IH.mono< (λ v Dv → le (w ∷ᶠ v) (∷-dom Dw Dv)))
      ; ∣∣≤   = λ f → ≤-trans (S.∣∣≤ _) (S.mono (λ w → IH.∣∣≤ (λ v → f (w ∷ᶠ v))))
      }
      where module IH = IsSum (isSumᶠ n)

    -- Σᵥ Πᵢ G i (v i) ≈ Πᵢ S (G i)
    Σ-Π : ∀ n (G : ℕ → X → A) → Σᶠ n (λ v → Π[< n ] (λ i → G i (v i))) ≈ (Π[< n ] λ i → S (G i))
    Σ-Π zero    G = refl
    Σ-Π (suc n) G =
      trans (S.cong (λ w → trans (IH.*ˡ (G 0 w) (λ v → Π[< n ] (λ i → G (suc i) (v i))))
                                 (*-cong refl (Σ-Π n (λ i → G (suc i))))))
            (S.*ʳ (Π[< n ] λ i → S (G (suc i))) (G 0))
      where module IH = IsSum (isSumᶠ n)

    Σᶠ-swap : ∀ {y} {Y : Set y} {T : (Y → A) → A} → Swap S T → ∀ n → Swap (Σᶠ n) T
    Σᶠ-swap sw zero    G = refl
    Σᶠ-swap {T = T} sw (suc n) G =
      trans (S.cong (λ w → Σᶠ-swap {T = T} sw n (λ v → G (w ∷ᶠ v))))
            (sw (λ w b → Σᶠ n (λ v → G (w ∷ᶠ v) b)))

    -- One term: G (norm n v) ≤ Σᶠ n G, given one term of S.
    Σᶠ-single≤ : (∀ f w → D w → (∀ w′ → D w′ → 0# ≤ f w′) → f w ≤ S f) →
                 ∀ n G v → Domᶠ D n v → (∀ v′ → Domᶠ D n v′ → 0# ≤ G v′) → G (norm n v) ≤ Σᶠ n G
    Σᶠ-single≤ single zero    G v Dv nn = ≤-refl
    Σᶠ-single≤ single (suc n) G v Dv nn =
      ≤-trans (Σᶠ-single≤ single n (λ v′ → G (v 0 ∷ᶠ v′)) (λ i → v (suc i))
                (λ i i<n → Dv (suc i) (s≤s i<n)) (λ v′ Dv′ → nn _ (∷-dom (Dv 0 (s≤s z≤n)) Dv′)))
              (single _ (v 0) (Dv 0 (s≤s z≤n))
                (λ w Dw → IsSum.nonneg< (isSumᶠ n) (λ v′ Dv′ → nn _ (∷-dom Dw Dv′))))

single-Σ : ∀ K f k → k ℕ.< K → (∀ k′ → k′ ℕ.< K → 0# ≤ f k′) → f k ≤ (Σ[< K ] f)
single-Σ K f k k<K nn = Σ-single≤ K k nn k<K

------------------------------------------------------------------------
-- UAT.PL.Lattice's vertex sums are sums over families

Σᵛ≈Σᶠ : ∀ d K f → Σᵛ d K f ≈ Σᶠ 0 (λ g → Σ[< K ] g) d f
Σᵛ≈Σᶠ zero    K f = refl
Σᵛ≈Σᶠ (suc d) K f = Σ-cong< K (λ k _ → Σᵛ≈Σᶠ d K (λ v → f (k ∷ᶠ v)))

------------------------------------------------------------------------
-- Permutations

-- For a permutation g of [N]: g i is j exactly when i is g⁻¹ j.
δ-perm : ∀ {N g} (p : IsPerm N g) i j → i ℕ.< N → j ℕ.< N → δ (g i) j ≈ δ (IsPerm.inv p j) i
δ-perm {N} {g} p i j i<N j<N = case (i ℕP.≟ inv j)
  where
  open IsPerm p

  case : Dec (i ≡ inv j) → δ (g i) j ≈ δ (inv j) i
  case (yes ≡.refl) = trans (≡.subst (λ k → δ k j ≈ 1#) (≡.sym (σ∘inv j j<N)) (δ-refl j))
                            (sym (δ-refl (inv j)))
  case (no i≢) = trans (δ-≢ (λ gi≡j → i≢ (≡.trans (≡.sym (inv∘σ i i<N)) (≡.cong inv gi≡j))))
                       (sym (δ-≢ (λ e → i≢ (≡.sym e))))

Σ-perm : ∀ {N σ} → IsPerm N σ → ∀ (G : ℕ → A) → (Σ[< N ] λ i → G (σ i)) ≈ (Σ[< N ] G)
Σ-perm {N} {σ} p G =
  trans (Σ-cong< N (λ i i<N → sym (Σ-δ N (σ i) G (maps i i<N))))
  (trans (Σ-swap (λ i j → δ (σ i) j * G j) N N)
  (Σ-cong< N (λ j j<N →
     trans (Σ-*ʳ (G j) (λ i → δ (σ i) j) N)
     (trans (*-cong (trans (Σ-cong< N (λ i i<N → trans (δ-perm p i j i<N j<N) (sym (*-identityʳ _))))
                           (Σ-δ N (inv j) (λ _ → 1#) (inv-maps j j<N)))
                    refl)
            (*-identityˡ (G j))))))
  where open IsPerm p
