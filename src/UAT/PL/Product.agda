{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Product hats on N-tuples of points (UAT.md, phase 4, step 5, part 1).
--
-- On the grid of UAT.PL.Lattice.Hats, over N-tuples V of vertices
-- (V i a vertex, i < N) and a permutation g of [N]:
--
--   Σᵗ N           the sum over N-tuples of vertices (UAT.Series.Σᶠ over
--                  the vertex sum)
--   W g V x        Πᵢ<N hat (V (g i)) (x i): nonnegative, and nonzero
--                  only if every x i is within h of the vertex V (g i)
--   Σᵗ-W           Σ_V W g V x = 1 on the box: group the factors by the
--                  value of g (Π-fiber); for a permutation every group
--                  is one hat, and the sum over V of a product of hats
--                  is the product of the sums Σ_w hat w (x (g⁻¹ j)) = 1
--   bound-W        ∣ F − Σ_V W g V x · val V ∣ ≤ ε, when ∣ F − val V ∣ ≤ ε
--                  for every V whose clamped vertices pt (V (g i)) are
--                  within h of the x i: the argument of
--                  UAT.PL.Lattice.bound, one factor at a time under ¬¬
--   hat-≤1         0 ≤ hat v x ≤ 1
--
-- The identity permutation gives the interpolant T x = Σ_V f(V)·Πᵢ hat (V i) (x i);
-- UAT.SetD uses every permutation, through Ryser's formula.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.PL.Product
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; nonneg-*∣∣; 0≤*0≤; *-mono-≤ˡ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; *-mono-≤-nonneg; -‿anti-≤)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)
open import Upstream.Series.Base F L
  using (δ; δ-refl; δ-≢; Π[<_]_; Π-cong<; Π-1; Π-nonneg; Π-zero; Π-δ; Π-fiber)
open import Upstream.Field.Abs F L using (∣x-t⊓u∣≤)
open import Upstream.Order.Properties isPseudoOrder using (≤⊎>-¬¬; ¬¬-≤)

open import UAT.Base F L using (Point; Tuple; _∈ᴮ[_,_]; _∈ᵀ[_,_]; Close; IsPerm)
open import UAT.Series F L using (IsSum; isSumΣ; Σᶠ; isSumᶠ; Σ-Π; Σᵛ≈Σᶠ; δ-perm)
open import UAT.PL.Lattice F L
  using (Vertex; Σᵛ; cut; cut-nonneg; lo-x; hi-y; module Hats)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Finite conjunctions under double negation

private
  ¬¬-all : ∀ {p} {P : ℕ → Set p} n → (∀ i → i ℕ.< n → ¬ ¬ P i) → ¬ ¬ (∀ i → i ℕ.< n → P i)
  ¬¬-all zero    nn k = k (λ i ())
  ¬¬-all {P = P} (suc n) nn k =
    ¬¬-all n (λ i i<n → nn i (ℕP.m≤n⇒m≤1+n i<n))
      (λ all → nn n (ℕP.n<1+n n) (λ pn → k (λ i i<sn → split i pn all (ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-pred i<sn)))))
    where
    split : ∀ i → P n → (∀ i → i ℕ.< n → P i) → i ℕ.< n ⊎ i ≡ n → P i
    split i pn all (inj₁ i<n)    = all i i<n
    split i pn all (inj₂ ≡.refl) = pn

  -- One fails, or all hold.
  some-or-all : ∀ {p q} {P : ℕ → Set p} {Q : ℕ → Set q} n → (∀ i → i ℕ.< n → P i ⊎ Q i) →
                (Σ[ i ∈ ℕ ] (i ℕ.< n × P i)) ⊎ (∀ i → i ℕ.< n → Q i)
  some-or-all zero    pq = inj₂ (λ i ())
  some-or-all {P = P} {Q} (suc n) pq =
    step (pq n (ℕP.n<1+n n)) (some-or-all n (λ i i<n → pq i (ℕP.m≤n⇒m≤1+n i<n)))
    where
    step : P n ⊎ Q n → (Σ[ i ∈ ℕ ] (i ℕ.< n × P i)) ⊎ (∀ i → i ℕ.< n → Q i) →
           (Σ[ i ∈ ℕ ] (i ℕ.< suc n × P i)) ⊎ (∀ i → i ℕ.< suc n → Q i)
    step _        (inj₁ (i , i<n , p)) = inj₁ (i , ℕP.m≤n⇒m≤1+n i<n , p)
    step (inj₁ p) (inj₂ _)             = inj₁ (n , ℕP.n<1+n n , p)
    step (inj₂ q) (inj₂ all)           = inj₂ (λ i i<sn → split i (ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-pred i<sn)))
      where
      split : ∀ i → i ℕ.< n ⊎ i ≡ n → Q i
      split i (inj₁ i<n)    = all i i<n
      split i (inj₂ ≡.refl) = q

------------------------------------------------------------------------
-- Product hats

module Product (d : ℕ) (l u : Point) (M N′ : ℕ) where

  open Hats d l u M N′

  -- Sums over vertices and over N-tuples of vertices.
  Σvx : (Vertex → A) → A
  Σvx = Σᶠ 0 (λ f → Σ[< K ] f) d

  isSumVx : IsSum _ Σvx
  isSumVx = isSumᶠ 0 (λ f → Σ[< K ] f) (isSumΣ K) d

  Σᵗ : ℕ → ((ℕ → Vertex) → A) → A
  Σᵗ N = Σᶠ (λ _ → 0) Σvx N

  isSumᵗ : ∀ N → IsSum _ (Σᵗ N)
  isSumᵗ N = isSumᶠ (λ _ → 0) Σvx isSumVx N

  hat-≤1 : ∀ v x → hat v x ≤ 1#
  hat-≤1 v x =
    ≤-respʳ-≈ s*h
      (*-mono-≤ˡ 0≤s (⊔-lub (≤-trans (+-mono-≤′ (hi-y d (T x) v h) (lo-x d (T x) v 0#))
                                     (≤-reflexive (solve 1 (λ h → h :- con (+ 0) := h) refl h)))
                            0≤h))
    where
    -- hi − lo ≤ h − 0, from hi ≤ h and 0 ≤ lo
    +-mono-≤′ : ∀ {p q r t} → p ≤ q → r ≤ t → (p - t) ≤ (q - r)
    +-mono-≤′ {p} {q} {r} {t} p≤q r≤t =
      ≤-trans (+-mono-≤ (- t) p≤q)
        (≤-respˡ-≈ (+-comm (- t) q) (≤-respʳ-≈ (+-comm (- r) q)
          (+-mono-≤ q (-‿anti-≤ r≤t))))

  W : (ℕ → ℕ) → ℕ → (ℕ → Vertex) → Tuple → A
  W g N V x = Π[< N ] λ i → hat (V (g i)) (x i)

  W-nonneg : ∀ g N V x → 0# ≤ W g N V x
  W-nonneg g N V x = Π-nonneg N (λ i _ → hat-nonneg (V (g i)) (x i))

  ----------------------------------------------------------------------
  -- The weights add up to 1

  Σᵗ-W : ∀ {N g x} → IsPerm N g → _∈ᵀ[_,_] {N} {d} x l u → (∀ i → i ℕ.< d → u i ≤ t i N′) →
         Σᵗ N (λ V → W g N V x) ≈ 1#
  Σᵗ-W {N} {g} {x} p x∈ u≤tN =
    trans (T.cong (λ V → Π-fiber N N g (λ i j → hat (V j) (x i)) maps))
    (trans (Σ-Π (λ _ → 0) Σvx isSumVx N (λ j w → Π[< N ] λ i → 1# + (δ (g i) j * (hat w (x i) - 1#))))
    (trans (Π-cong< N (λ j j<N → trans (V.cong (λ w → one j j<N w))
                                       (trans (sym (Σᵛ≈Σᶠ d K (λ w → hat w (x (inv j)))))
                                              (Σᵛ-hat (x∈ (inv j) (inv-maps j j<N)) u≤tN))))
           (Π-1 N)))
    where
    open IsPerm p
    module T = IsSum (isSumᵗ N)
    module V = IsSum isSumVx

    one : ∀ j → j ℕ.< N → ∀ w → (Π[< N ] λ i → 1# + (δ (g i) j * (hat w (x i) - 1#))) ≈ hat w (x (inv j))
    one j j<N w =
      trans (Π-cong< N (λ i i<N → +-cong refl (*-cong (δ-perm p i j i<N j<N) refl)))
            (Π-δ N (inv j) (λ i → hat w (x i)) (inv-maps j j<N))

  ----------------------------------------------------------------------
  -- The interpolation error

  bound-W : ∀ {N g x Fx ε} (val : (ℕ → Vertex) → A) → IsPerm N g → _∈ᵀ[_,_] {N} {d} x l u →
            (∀ i → i ℕ.< d → u i ≤ t i N′) →
            (∀ V → (∀ i → i ℕ.< N → Close d h (x i) (pt (V (g i)))) → ∣ Fx - val V ∣ ≤ ε) →
            ∣ Fx - Σᵗ N (λ V → W g N V x * val V) ∣ ≤ ε
  bound-W {N} {g} {x} {Fx} {ε} val p x∈ u≤tN near =
    ∣∣≤-resp-≈ split
      (≤-trans (T.∣∣≤ _)
      (≤-trans (T.mono term)
               (≤-reflexive (trans (T.*ˡ ε φ) (trans (*-cong refl (Σᵗ-W p x∈ u≤tN)) (*-identityʳ ε))))))
    where
    module T = IsSum (isSumᵗ N)

    φ : (ℕ → Vertex) → A
    φ V = W g N V x

    split : Σᵗ N (λ V → φ V * (Fx - val V)) ≈ (Fx - Σᵗ N (λ V → φ V * val V))
    split =
      trans (T.cong (λ V → solve 3 (λ p F w → p :* (F :- w) := F :* p :- p :* w) refl (φ V) Fx (val V)))
      (trans (T.minus (λ V → Fx * φ V) (λ V → φ V * val V))
             (+-cong (trans (T.*ˡ Fx φ) (trans (*-cong refl (Σᵗ-W p x∈ u≤tN)) (*-identityʳ Fx))) refl))

    c : (ℕ → Vertex) → ℕ → A
    c V i = cut d (T (x i)) (V (g i)) 0# h

    term : ∀ V → ∣ φ V * (Fx - val V) ∣ ≤ (ε * φ V)
    term V = ≤-respˡ-≈ (nonneg-*∣∣ (W-nonneg g N V x) Δ)
               (¬¬-≤ (¬¬-all N (λ i _ → ≤⊎>-¬¬ (c V i) 0#)) (λ all → case (some-or-all N all)))
      where
      Δ = Fx - val V

      case : (Σ[ i ∈ ℕ ] (i ℕ.< N × c V i ≤ 0#)) ⊎ (∀ i → i ℕ.< N → 0# < c V i) →
             (φ V * ∣ Δ ∣) ≤ (ε * φ V)
      case (inj₁ (i , i<N , c≤0)) =
        ≤-reflexive (trans (*-cong φ≈0 refl) (trans (zeroˡ ∣ Δ ∣) (sym (trans (*-cong refl φ≈0) (zeroʳ ε)))))
        where
        φ≈0 : φ V ≈ 0#
        φ≈0 = Π-zero N i i<N
                (trans (*-cong refl (≤-antisym′ c≤0 (cut-nonneg d (T (x i)) (V (g i)) 0# h))) (zeroʳ s))
      case (inj₂ all) =
        ≤-respʳ-≈ (*-comm (φ V) ε)
          (*-mono-≤ˡ (W-nonneg g N V x)
            (near V (λ i i<N j j<d →
              ∣x-t⊓u∣≤ (_∈[_,_].hi (x∈ i i<N j j<d)) (hat-near (V (g i)) (x i) (all i i<N) j j<d))))
