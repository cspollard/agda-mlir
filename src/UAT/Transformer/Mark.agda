{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Marking a token (UAT.md, phase 6, step 2): the algebra behind
-- "f_i X = F ((x_j, [j = i]))_j".
--
--   markAff d₀ a        Aᵈ⁰ → Aᵈ⁰⁺¹, x ↦ (x, a)               (aff-mark)
--   marked x w          the tuple of points (x j, w j) = pick d₀ (x j) (w j)
--   δ-case              [i = j] is 1 for i ≡ j, and 0 otherwise
--   marked-sum          for a network φ, Σⱼ<N φ (x j, [i = j]) t
--                       ≈ Σⱼ φ (x j, 0) t + (φ (x i, 1) t − φ (x i, 0) t)
--   row-sum             Σᵢ<D (ν δ a i + (δ b i − δ c i)) y i
--                       ≈ ν y a + (y b − y c)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Transformer.Mark
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base as Sum using (_⊎_; inj₁; inj₂; [_,_]; [_,_]′)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; _≢_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-zero; Σ-+; Σ-*ˡ)
open import Upstream.Series.Base F L using (δ; Σ-δ; δ-≢; δ-refl)

open import UAT.Base F L using (Point; Tuple)
open import UAT.Family using (pick; pick-<; pick-+)
open import UAT.Net.Deep F L
  using (Deep; Affine; aff; ⟦_⟧ᵈ; ⟦⟧ᵈ-cong; pick-cong; ≡⇒≈)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- (x, a)

markAff : ∀ d₀ → A → Affine d₀ (suc d₀)
markAff d₀ c = record { W = λ j i → δ j i ; b = pick d₀ (λ _ → 0#) (λ _ → c) }

aff-mark : ∀ d₀ c (x : Point) j → j ℕ.< suc d₀ → aff (markAff d₀ c) x j ≈ pick d₀ x (λ _ → c) j
aff-mark d₀ c x j j<sd = split (ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-pred j<sd))
  where
  below : j ℕ.< d₀ → aff (markAff d₀ c) x j ≈ pick d₀ x (λ _ → c) j
  below j<d₀ =
    trans (+-cong (Σ-δ d₀ j x j<d₀) (≡⇒≈ (pick-< d₀ (λ _ → 0#) (λ _ → c) j j<d₀)))
    (trans (+-identityʳ _) (≡⇒≈ (≡.sym (pick-< d₀ x (λ _ → c) j j<d₀))))

  at : j ≡ d₀ → aff (markAff d₀ c) x j ≈ pick d₀ x (λ _ → c) j
  at ≡.refl =
    trans (+-cong (trans (Σ-cong< d₀ (λ i i<d₀ → trans (*-cong (δ-≢ (λ e → ℕP.<-irrefl (≡.sym e) i<d₀)) refl) (zeroˡ _)))
                         (Σ-zero d₀))
                  (≡⇒≈ (pick-at d₀ (λ _ → 0#) (λ _ → c))))
    (trans (+-identityˡ c) (≡⇒≈ (≡.sym (pick-at d₀ x (λ _ → c)))))
    where
    pick-at : ∀ n (p q : ℕ → A) → pick n p q n ≡ q 0
    pick-at n p q = ≡.subst (λ e → pick n p q e ≡ q 0) (ℕP.+-identityʳ n) (pick-+ n p q 0)

  split : j ℕ.< d₀ ⊎ j ≡ d₀ → aff (markAff d₀ c) x j ≈ pick d₀ x (λ _ → c) j
  split = [ below , at ]

-- The points (x j, w j).
marked : ℕ → Tuple → (ℕ → A) → Tuple
marked d₀ x w j = pick d₀ (x j) (λ _ → w j)

------------------------------------------------------------------------
-- [i = j]

δ-case : ∀ i j → (i ≡ j × δ i j ≈ 1#) ⊎ (i ≢ j × δ i j ≈ 0#)
δ-case zero    zero    = inj₁ (≡.refl , refl)
δ-case zero    (suc j) = inj₂ ((λ ()) , refl)
δ-case (suc i) zero    = inj₂ ((λ ()) , refl)
δ-case (suc i) (suc j) =
  Sum.map (λ { (e , d) → ≡.cong suc e , d }) (λ { (n , d) → (λ e → n (ℕP.suc-injective e)) , d }) (δ-case i j)

-- Marking token j or not, in a sum over the tokens.
marked-sum : ∀ d₀ {m D} (φ : Deep (suc d₀) D m) N (x : Tuple) i t → i ℕ.< N →
  (Σ[< N ] λ j → ⟦ φ ⟧ᵈ (marked d₀ x (λ k → δ i k) j) t)
  ≈ ((Σ[< N ] λ j → ⟦ φ ⟧ᵈ (pick d₀ (x j) (λ _ → 0#)) t)
     + (⟦ φ ⟧ᵈ (pick d₀ (x i) (λ _ → 1#)) t - ⟦ φ ⟧ᵈ (pick d₀ (x i) (λ _ → 0#)) t))
marked-sum d₀ φ N x i t i<N =
  trans (Σ-cong< N (λ j _ → term j))
  (trans (Σ-+ (λ j → φ⁰ j) (λ j → δ i j * Δ j) N)
         (+-cong refl (Σ-δ N i Δ i<N)))
  where
  φᵃ : A → ℕ → A
  φᵃ c j = ⟦ φ ⟧ᵈ (pick d₀ (x j) (λ _ → c)) t
  φ⁰ φ¹ Δ : ℕ → A
  φ⁰ = φᵃ 0#
  φ¹ = φᵃ 1#
  Δ j = φ¹ j - φ⁰ j

  term : ∀ j → ⟦ φ ⟧ᵈ (marked d₀ x (λ k → δ i k) j) t ≈ (φ⁰ j + (δ i j * Δ j))
  term j = [ yes , no ]′ (δ-case i j)
    where
    yes : i ≡ j × δ i j ≈ 1# → ⟦ φ ⟧ᵈ (marked d₀ x (λ k → δ i k) j) t ≈ (φ⁰ j + (δ i j * Δ j))
    yes (_ , d) =
      trans (⟦⟧ᵈ-cong φ (λ e _ → pick-cong d₀ {x j} {x j} {λ _ → δ i j} {λ _ → 1#} (λ _ → refl) (λ _ → d) e) t)
            (sym (trans (+-cong refl (trans (*-cong d refl) (*-identityˡ _)))
                        (solve 2 (λ p q → p :+ (q :- p) := q) refl (φ⁰ j) (φ¹ j))))
    no : i ≢ j × δ i j ≈ 0# → ⟦ φ ⟧ᵈ (marked d₀ x (λ k → δ i k) j) t ≈ (φ⁰ j + (δ i j * Δ j))
    no (_ , d) =
      trans (⟦⟧ᵈ-cong φ (λ e _ → pick-cong d₀ {x j} {x j} {λ _ → δ i j} {λ _ → 0#} (λ _ → refl) (λ _ → d) e) t)
            (sym (trans (+-cong refl (trans (*-cong d refl) (zeroˡ _))) (+-identityʳ _)))

------------------------------------------------------------------------
-- A row that reads three coordinates

row-sum : ∀ D ν a b c (y : Point) → a ℕ.< D → b ℕ.< D → c ℕ.< D →
          (Σ[< D ] λ i → (((ν * δ a i) + (δ b i + ((- 1#) * δ c i))) * y i))
          ≈ ((ν * y a) + (y b + ((- 1#) * y c)))
row-sum D ν a b c y a<D b<D c<D =
  trans (Σ-cong D (λ i → solve 5 (λ ν x y′ z w → ((ν :* x) :+ (y′ :+ ((:- con (+ 1)) :* z))) :* w
                                                 := (ν :* (x :* w)) :+ ((y′ :* w) :+ ((:- con (+ 1)) :* (z :* w))))
                                 refl ν (δ a i) (δ b i) (δ c i) (y i)))
  (trans (Σ-+ (λ i → ν * (δ a i * y i)) (λ i → (δ b i * y i) + ((- 1#) * (δ c i * y i))) D)
  (+-cong (trans (Σ-*ˡ ν (λ i → δ a i * y i) D) (*-cong refl (Σ-δ D a y a<D)))
          (trans (Σ-+ (λ i → δ b i * y i) (λ i → (- 1#) * (δ c i * y i)) D)
                 (+-cong (Σ-δ D b y b<D) (trans (Σ-*ˡ (- 1#) (λ i → δ c i * y i) D) (*-cong refl (Σ-δ D c y c<D)))))))
