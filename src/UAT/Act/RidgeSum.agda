{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sums of ridge powers (UAT.md, phase 7, step 5).
--
-- `RS d f` says that f on Aᵈ is, pointwise up to ≈, a finite sum of
-- ridge powers c · (w · x + β)ᵏ (an inductive predicate, so no list of
-- terms is carried):
--
--   ridge c w β k, radd    one term; a sum of two
--   RS-cong, RS-const, RS-Σ, RS-scale, RS-+    closure under the obvious operations
--   ridge-mul              the product of two ridge powers is a ridge sum
--                          (UAT.Act.Diff.polar; 1/n! from inv-fac)
--   RS-*                   ridge sums are closed under products
--
-- Bernstein polynomials are ridge sums: b n k from de Casteljau's
-- recursion is built by RS-1- and RS-*; the product basis Bᵈ by induction
-- on d (RS-Bᵈ); the sum over vertices by RS-Σᵛ; each coordinate of
-- UAT.Poly.Bernstein's shrink is a ridge power of degree 1 (RS-shrink).
--
--   RS-Bernᴮ               Bernᴮ d l u K′ m f is a ridge sum, for every f
--
-- No monomial expansion of the Bernstein polynomial is made.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.RidgeSum
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-cong<; Σ-+; Σ-*ˡ; Σ-zero)
open import Upstream.Series.Base F L using (δ; Σ-δ)

open import UAT.Base F L using (Point)
open import UAT.Family using (_∷ᶠ_)
open import UAT.PL.Lattice F L using (Vertex; Σᵛ)
open import UAT.Poly.Bernstein F L using (b; Bᵈ; Bern; Bernᴮ; shrink)
open import UAT.Act.Sum F L using (lin)
open import UAT.Act.Diff F L using (pow; pow-cong; fac; facA; Sg; polar)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- The syntax

-- RS d f: f on Aᵈ is a finite sum of ridge powers c · (w · x + β)ᵏ
-- (up to ≈, pointwise).
data RS (d : ℕ) : (Point → A) → Set (a ⊔ˡ ℓ) where
  ridge : ∀ {f} c w β k → (∀ x → f x ≈ (c * pow (lin d w x + β) k)) → RS d f
  radd  : ∀ {f g h} → RS d f → RS d g → (∀ x → h x ≈ (f x + g x)) → RS d h

module _ {d : ℕ} where

  RS-cong : ∀ {f g} → (∀ x → g x ≈ f x) → RS d f → RS d g
  RS-cong e (ridge c w β k q) = ridge c w β k (λ x → trans (e x) (q x))
  RS-cong e (radd p p′ q)     = radd p p′ (λ x → trans (e x) (q x))

  RS-const : ∀ c → RS d (λ _ → c)
  RS-const c = ridge c (λ _ → 0#) 0# 0 (λ x → sym (*-identityʳ c))

  RS-Σ : ∀ n {g : ℕ → Point → A} → (∀ j → RS d (g j)) → RS d (λ x → Σ[< n ] λ j → g j x)
  RS-Σ zero    p = RS-const 0#
  RS-Σ (suc n) p = radd (RS-Σ n p) (p n) (λ x → refl)

  RS-scale : ∀ {f} c → RS d f → RS d (λ x → c * f x)
  RS-scale c (ridge c′ w β k q) =
    ridge (c * c′) w β k (λ x → trans (*-cong refl (q x)) (sym (*-assoc c c′ _)))
  RS-scale c (radd p p′ q) =
    radd (RS-scale c p) (RS-scale c p′) (λ x → trans (*-cong refl (q x)) (distribˡ c _ _))

  RS-+ : ∀ {f g} → RS d f → RS d g → RS d (λ x → f x + g x)
  RS-+ p q = radd p q (λ x → refl)

------------------------------------------------------------------------
-- Products

-- 1/n!
inv-fac : ∀ n → Σ[ ι ∈ A ] ((facA n * ι) ≈ 1#)
inv-fac n = go n (fac-suc n)
  where
  fac-suc : ∀ n → Σ[ m ∈ ℕ ] fac n ≡ suc m
  fac-suc zero    = 0 , ≡.refl
  fac-suc (suc n) = step n (fac-suc n)
    where
    step : ∀ n → Σ[ m ∈ ℕ ] fac n ≡ suc m → Σ[ m ∈ ℕ ] fac (suc n) ≡ suc m
    step n (m , e) = ≡.subst (λ z → Σ[ m′ ∈ ℕ ] suc n ℕ.* z ≡ suc m′) (≡.sym e)
                             (m ℕ.+ n ℕ.* suc m , ≡.refl)
  go : ∀ n → Σ[ m ∈ ℕ ] fac n ≡ suc m → Σ[ ι ∈ A ] ((facA n * ι) ≈ 1#)
  go n (m , e) = 1/[1+ m ] ,
    ≡.subst (λ z → (fromℕ z * 1/[1+ m ]) ≈ 1#) (≡.sym e) (1/[1+]-inverse m)

lin-comb : ∀ d (B C : A) (w w′ : ℕ → A) x →
           lin d (λ i → (B * w i) + (C * w′ i)) x ≈ ((B * lin d w x) + (C * lin d w′ x))
lin-comb d B C w w′ x =
  trans (Σ-cong d (λ i → solve 5 (λ B C u v y → (B :* u :+ C :* v) :* y := B :* (u :* y) :+ C :* (v :* y)) refl B C (w i) (w′ i) (x i)))
  (trans (Σ-+ _ _ d) (+-cong (Σ-*ˡ B _ d) (Σ-*ˡ C _ d)))

dbl : ∀ m n (Cc : A) (σp σq : ℕ → A) (P : ℕ → ℕ → A) →
      (Cc * (Σ[< m ] λ B → σp B * (Σ[< n ] λ C → σq C * P B C)))
      ≈ (Σ[< m ] λ B → Σ[< n ] λ C → ((Cc * σp B) * σq C) * P B C)
dbl m n Cc σp σq P =
  trans (sym (Σ-*ˡ Cc _ m))
        (Σ-cong m (λ B →
          trans (sym (*-assoc Cc (σp B) _))
          (trans (sym (Σ-*ˡ (Cc * σp B) _ n))
                 (Σ-cong n (λ C → sym (*-assoc (Cc * σp B) (σq C) (P B C)))))))

module _ {d : ℕ} where

  -- the product of two ridge powers is a sum of ridge powers (polarization)
  ridge-mul : ∀ c₁ w₁ β₁ p c₂ w₂ β₂ q →
              RS d (λ x → (c₁ * pow (lin d w₁ x + β₁) p) * (c₂ * pow (lin d w₂ x + β₂) q))
  ridge-mul c₁ w₁ β₁ p c₂ w₂ β₂ q =
    RS-cong (λ x → sym (eq x)) (RS-Σ (suc p) {g = λ B x → Σ[< suc q ] λ C → (K B C * pow (lin d (W B C) x + β′ B C) n)}
                (λ B → RS-Σ (suc q) (λ C → ridge (K B C) (W B C) (β′ B C) n (λ x → refl))))
    where
    n  = q ℕ.+ p
    ι  = proj₁ (inv-fac n)
    fi = proj₂ (inv-fac n)
    Cc = (c₁ * c₂) * ι

    K : ℕ → ℕ → A
    K B C = (Cc * Sg p B) * Sg q C

    W : ℕ → ℕ → ℕ → A
    W B C i = (fromℕ B * w₁ i) + (fromℕ C * w₂ i)

    β′ : ℕ → ℕ → A
    β′ B C = (fromℕ B * β₁) + (fromℕ C * β₂)

    eq : ∀ x → (Σ[< suc p ] λ B → Σ[< suc q ] λ C → (K B C * pow (lin d (W B C) x + β′ B C) n))
               ≈ ((c₁ * pow (lin d w₁ x + β₁) p) * (c₂ * pow (lin d w₂ x + β₂) q))
    eq x =
      trans (Σ-cong (suc p) (λ B → Σ-cong (suc q) (λ C → *-cong refl (pow-cong n (arg B C)))))
      (trans (sym (dbl (suc p) (suc q) Cc (Sg p) (Sg q) (λ B C → pow ((fromℕ B * s) + (fromℕ C * t)) n)))
      (trans (*-cong refl (polar p q s t))
      (trans (solve 6 (λ c₁ c₂ ι F S T → (c₁ :* c₂ :* ι) :* (F :* (S :* T)) :=
                                         (c₁ :* c₂) :* ((F :* ι) :* (S :* T))) refl
                      c₁ c₂ ι (facA n) (pow s p) (pow t q))
      (trans (*-cong refl (*-cong fi refl))
             (solve 5 (λ c₁ c₂ S T e → (c₁ :* c₂) :* (con (+ 1) :* (S :* T)) := (c₁ :* S) :* (c₂ :* T)) refl
                      c₁ c₂ (pow s p) (pow t q) 0#)))))
      where
      s = lin d w₁ x + β₁
      t = lin d w₂ x + β₂
      arg : ∀ B C → ((lin d (W B C) x) + β′ B C) ≈ ((fromℕ B * s) + (fromℕ C * t))
      arg B C = trans (+-cong (lin-comb d (fromℕ B) (fromℕ C) w₁ w₂ x) refl)
                  (solve 6 (λ B C u v b c → (B :* u :+ C :* v) :+ (B :* b :+ C :* c) := B :* (u :+ b) :+ C :* (v :+ c)) refl
                           (fromℕ B) (fromℕ C) (lin d w₁ x) (lin d w₂ x) β₁ β₂)

  ridge-mulʳ : ∀ {f g : Point → A} c₁ w₁ β₁ p → (∀ x → f x ≈ (c₁ * pow (lin d w₁ x + β₁) p)) → RS d g →
               RS d (λ x → f x * g x)
  ridge-mulʳ c₁ w₁ β₁ p e (ridge c₂ w₂ β₂ q e₂) =
    RS-cong (λ x → *-cong (e x) (e₂ x)) (ridge-mul c₁ w₁ β₁ p c₂ w₂ β₂ q)
  ridge-mulʳ c₁ w₁ β₁ p e (radd r r′ e₂) =
    radd (ridge-mulʳ c₁ w₁ β₁ p e r) (ridge-mulʳ c₁ w₁ β₁ p e r′)
         (λ x → trans (*-cong refl (e₂ x)) (distribˡ _ _ _))

  -- Ridge sums are closed under products.
  RS-* : ∀ {f g : Point → A} → RS d f → RS d g → RS d (λ x → f x * g x)
  RS-* (ridge c w β k e) q = ridge-mulʳ c w β k e q
  RS-* (radd p p′ e) q =
    radd (RS-* p q) (RS-* p′ q) (λ x → trans (*-cong (e x) refl) (distribʳ _ _ _))

------------------------------------------------------------------------
-- Bernstein polynomials are ridge sums

  RS-1- : ∀ {y} → RS d y → RS d (λ x → 1# - y x)
  RS-1- {y} p = RS-cong (λ x → solve 1 (λ y → con (+ 1) :- y := con (+ 1) :+ :- con (+ 1) :* y) refl (y x))
                    (RS-+ (RS-const 1#) (RS-scale (- 1#) p))

  -- the basis polynomial b n k of de Casteljau, composed with a ridge sum
  RS-b : ∀ n k {y} → RS d y → RS d (λ x → b n k (y x))
  RS-b zero    zero    p = RS-const 1#
  RS-b zero    (suc k) p = RS-const 0#
  RS-b (suc n) zero    p = RS-* (RS-1- p) (RS-b n 0 p)
  RS-b (suc n) (suc k) p = RS-+ (RS-* (RS-1- p) (RS-b n (suc k) p)) (RS-* p (RS-b n k p))

  -- the product basis, given each coordinate as a ridge sum
  RS-Bᵈ : ∀ d′ n (Y : ℕ → Point → A) v → (∀ i → i ℕ.< d′ → RS d (Y i)) →
          RS d (λ x → Bᵈ d′ n (λ i → Y i x) v)
  RS-Bᵈ zero    n Y v h = RS-const 1#
  RS-Bᵈ (suc d′) n Y v h =
    RS-* (RS-b n (v 0) (h 0 (s≤s z≤n)))
         (RS-Bᵈ d′ n (λ i → Y (suc i)) (λ i → v (suc i)) (λ i i<d → h (suc i) (s≤s i<d)))

  RS-Σᵛ : ∀ d′ K {g : Vertex → Point → A} → (∀ v → RS d (g v)) → RS d (λ x → Σᵛ d′ K (λ v → g v x))
  RS-Σᵛ zero    K p = p (λ _ → 0)
  RS-Σᵛ (suc d′) K {g} p = RS-Σ K (λ k → RS-Σᵛ d′ K {g = λ v → g (k ∷ᶠ v)} (λ v → p (k ∷ᶠ v)))

  -- each coordinate of shrink is a ridge power (of degree 1)
  RS-shrink : ∀ l K′ i → i ℕ.< d → RS d (λ x → shrink l K′ x i)
  RS-shrink l K′ i i<d =
    ridge 1/[1+ K′ ] (δ i) (- l i) 1
      (λ x → trans (*-comm (x i - l i) 1/[1+ K′ ])
             (*-cong refl (trans (solve 2 (λ x l → x :- l := (x :+ :- l) :* con (+ 1)) refl (x i) (l i))
                                 (*-cong (+-cong (sym (Σ-δ d i x i<d)) refl) refl))))

  RS-Bernᴮ : ∀ l u K′ m f → RS d (Bernᴮ d l u K′ m f)
  RS-Bernᴮ l u K′ m f =
    RS-Σᵛ d (suc (suc m)) (λ v →
      RS-scale _ (RS-Bᵈ d (suc m) (λ i x → shrink l K′ x i) v (λ i i<d → RS-shrink l K′ i i<d)))
