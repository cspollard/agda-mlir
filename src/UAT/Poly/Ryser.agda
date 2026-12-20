{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Ryser's formula (UAT.md, phase 4, step 5): for an N × N family Y,
--
--   Σ_{s ∈ {0,1}ᴺ} sgn s · Πᵢ<N Σⱼ<N s j · Y i j  ≈  Σ_{g : [N] → [N]} ε g · Πᵢ<N Y i (g i)
--
-- with sgn s = Πⱼ (−1)^(1 − s j) and ε g = Πⱼ<N (1 − miss g j), where
-- miss g j = Πᵢ<N (1 − δ (g i) j) is 1 if j is not a value of g and 0
-- if it is.  So ε g is 1 for surjective g and 0 otherwise (ε-hit,
-- ε-miss), and a surjective g : [N] → [N] is a permutation (perm, by
-- stdlib's pigeonhole on Fin).  The right-hand side is the permanent.
--
-- Proof, for each s: expand the product of sums into a sum over maps g
-- (UAT.Series.Σ-Π), exchange the sums over s and g, and sum over s for
-- fixed g: group Πᵢ s (g i) by the value of g (Upstream's Π-fiber), so
-- the sum over s is again a product of sums, of one term per j:
-- Σ_{b ∈ {0, 1}} (−1)^(1 − b)·(b if j is hit, else 1) = 1 − miss g j.
--
-- Pure algebra over a commutative ring: a candidate for agda-reals or
-- the standard library (UPSTREAM.md, "Proposals").
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Poly.Ryser
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base as Fin using (Fin; toℕ; fromℕ<; punchOut)
import Data.Fin.Properties as FinP
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; _≢_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)
open import Upstream.Series.Base F L
  using (δ; δ-refl; δ-≢; Π[<_]_; Π-cong<; Π-cong; Π-1; Π-*; Π-zero; Π-fiber)

open import UAT.Base F L using (IsPerm)
open import UAT.Series F L using (IsSum; Swap; Swap-sym; isSumΣ; swapΣ; Σᶠ; Domᶠ; isSumᶠ; Σ-Π; Σᶠ-swap)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Subsets, maps, signs

-- Sums over subsets s ∈ {0,1}ᴺ and over maps g : [N] → [N].
ΣS ΣG : ℕ → ((ℕ → ℕ) → A) → A
ΣS N = Σᶠ 0 (λ f → Σ[< 2 ] f) N
ΣG N = Σᶠ 0 (λ f → Σ[< N ] f) N

isSumS : ∀ N → IsSum (Domᶠ 0 (λ f → Σ[< 2 ] f) (λ b → b ℕ.< 2) N) (ΣS N)
isSumS N = isSumᶠ 0 (λ f → Σ[< 2 ] f) (isSumΣ 2) N

isSumG : ∀ N → IsSum (Domᶠ 0 (λ f → Σ[< N ] f) (λ k → k ℕ.< N) N) (ΣG N)
isSumG N = isSumᶠ 0 (λ f → Σ[< N ] f) (isSumΣ N) N

-- The membership 0/1 of an entry of s, and its sign.
ind sg : ℕ → A
ind zero    = 0#
ind (suc _) = 1#
sg zero    = - 1#
sg (suc _) = 1#

sgn : ℕ → (ℕ → ℕ) → A
sgn N s = Π[< N ] λ j → sg (s j)

-- 1 if j is not a value of g on [N], 0 if it is.
miss : ℕ → (ℕ → ℕ) → ℕ → A
miss N g j = Π[< N ] λ i → 1# + (δ (g i) j * (0# - 1#))

ε : ℕ → (ℕ → ℕ) → A
ε N g = Π[< N ] λ j → 1# - miss N g j

------------------------------------------------------------------------
-- The formula

private
  -- The b-th term of the sum over the j-th entry of s.
  Q : ℕ → (ℕ → ℕ) → ℕ → ℕ → A
  Q N g j b = Π[< N ] λ i → 1# + (δ (g i) j * (ind b - 1#))

  Q1 : ∀ N g j → Q N g j 1 ≈ 1#
  Q1 N g j = trans (Π-cong N (λ i → solve 1 (λ d → con (+ 1) :+ (d :* (con (+ 1) :- con (+ 1))) := con (+ 1))
                                            refl (δ (g i) j)))
                   (Π-1 N)

  -- Σ over s of sgn s · Πᵢ s (g i), for g into [N].
  sum-s : ∀ N g → (∀ i → i ℕ.< N → g i ℕ.< N) →
          ΣS N (λ s → sgn N s * (Π[< N ] λ i → ind (s (g i)))) ≈ ε N g
  sum-s N g g< =
    trans (IsSum.cong (isSumS N) (λ s →
             trans (*-cong refl (Π-fiber N N g (λ i j → ind (s j)) g<))
                   (sym (Π-* (λ j → sg (s j)) (λ j → Q N g j (s j)) N))))
    (trans (Σ-Π 0 (λ f → Σ[< 2 ] f) (isSumΣ 2) N (λ j b → sg b * Q N g j b))
           (Π-cong N (λ j → trans (+-cong refl (*-cong refl (Q1 N g j)))
                                  (solve 1 (λ q → (con (+ 0) :+ ((:- con (+ 1)) :* q)) :+ (con (+ 1) :* con (+ 1))
                                                   := con (+ 1) :- q)
                                         refl (miss N g j)))))

  swapSG : ∀ N → Swap (ΣS N) (ΣG N)
  swapSG N =
    Σᶠ-swap 0 (λ f → Σ[< 2 ] f) (isSumΣ 2) {T = ΣG N}
      (Swap-sym {S = ΣG N} {T = λ f → Σ[< 2 ] f}
        (Σᶠ-swap 0 (λ f → Σ[< N ] f) (isSumΣ N) {T = λ f → Σ[< 2 ] f} (swapΣ N 2) N))
      N

ryser : ∀ N (Y : ℕ → ℕ → A) →
        ΣS N (λ s → sgn N s * (Π[< N ] λ i → Σ[< N ] λ j → ind (s j) * Y i j))
        ≈ ΣG N (λ g → ε N g * (Π[< N ] λ i → Y i (g i)))
ryser N Y =
  trans (S.cong (λ s → trans (*-cong refl (trans (sym (Σ-Π 0 (λ f → Σ[< N ] f) (isSumΣ N) N
                                                         (λ i j → ind (s j) * Y i j)))
                                                  (G.cong (λ g → Π-* (λ i → ind (s (g i))) (λ i → Y i (g i)) N))))
                             (trans (sym (G.*ˡ (sgn N s) _))
                                    (G.cong (λ g → sym (*-assoc (sgn N s) (Πs s g) (ΠY g)))))))
  (trans (swapSG N (λ s g → (sgn N s * Πs s g) * ΠY g))
         (G.cong< (λ g g< → trans (S.*ʳ (ΠY g) (λ s → sgn N s * Πs s g))
                                  (*-cong (sum-s N g g<) refl))))
  where
  module S = IsSum (isSumS N)
  module G = IsSum (isSumG N)

  Πs : (ℕ → ℕ) → (ℕ → ℕ) → A
  Πs s g = Π[< N ] λ i → ind (s (g i))

  ΠY : (ℕ → ℕ) → A
  ΠY g = Π[< N ] λ i → Y i (g i)

------------------------------------------------------------------------
-- ε is 1 on surjections and 0 otherwise

Hits : ℕ → (ℕ → ℕ) → Set
Hits N g = ∀ j → j ℕ.< N → Σ[ i ∈ ℕ ] (i ℕ.< N × g i ≡ j)

ε-hit : ∀ N g → Hits N g → ε N g ≈ 1#
ε-hit N g hit =
  trans (Π-cong< N (λ j j<N → trans (+-cong refl (-‿cong (miss≈0 j j<N)))
                                    (solve 0 (con (+ 1) :- con (+ 0) := con (+ 1)) refl)))
        (Π-1 N)
  where
  miss≈0 : ∀ j → j ℕ.< N → miss N g j ≈ 0#
  miss≈0 j j<N = Π-zero N i i<N
    (trans (+-cong refl (*-cong (≡.subst (λ k → δ k j ≈ 1#) (≡.sym gi≡j) (δ-refl j)) refl))
           (solve 0 (con (+ 1) :+ (con (+ 1) :* (con (+ 0) :- con (+ 1))) := con (+ 0)) refl))
    where
    i = proj₁ (hit j j<N)
    i<N = proj₁ (proj₂ (hit j j<N))
    gi≡j = proj₂ (proj₂ (hit j j<N))

ε-miss : ∀ N g j → j ℕ.< N → (∀ i → i ℕ.< N → g i ≢ j) → ε N g ≈ 0#
ε-miss N g j j<N none = Π-zero N j j<N
  (trans (+-cong refl (-‿cong (trans (Π-cong< N (λ i i<N →
            trans (+-cong refl (*-cong (δ-≢ (none i i<N)) refl))
                  (solve 1 (λ m → con (+ 1) :+ (con (+ 0) :* m) := con (+ 1)) refl (0# - 1#))))
                                     (Π-1 N))))
         (-‿inverseʳ 1#))

------------------------------------------------------------------------
-- Bounded search

private
  search′ : ∀ n {P : ℕ → Set} → (∀ i → Dec (P i)) →
            (Σ[ i ∈ ℕ ] (i ℕ.< n × P i)) ⊎ (∀ i → i ℕ.< n → ¬ P i)
  search′ zero    P? = inj₂ (λ i ())
  search′ (suc n) P? = step (P? n) (search′ n P?)
    where
    step : Dec _ → (Σ[ i ∈ ℕ ] (i ℕ.< n × _)) ⊎ (∀ i → i ℕ.< n → ¬ _) → _
    step _       (inj₁ (i , i<n , p)) = inj₁ (i , ℕP.m≤n⇒m≤1+n i<n , p)
    step (yes p) (inj₂ _)             = inj₁ (n , ℕP.n<1+n n , p)
    step (no ¬p) (inj₂ none)          = inj₂ (λ i i<sn → split i (ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-pred i<sn)))
      where
      split : ∀ i → i ℕ.< n ⊎ i ≡ n → ¬ _
      split i (inj₁ i<n)    = none i i<n
      split i (inj₂ ≡.refl) = ¬p

  -- All j < n satisfy P, or one does not.
  all′ : ∀ n {P Q : ℕ → Set} → (∀ j → P j ⊎ Q j) →
         (∀ j → j ℕ.< n → P j) ⊎ (Σ[ j ∈ ℕ ] (j ℕ.< n × Q j))
  all′ zero    pq = inj₁ (λ j ())
  all′ (suc n) pq = step (pq n) (all′ n pq)
    where
    step : _ ⊎ _ → (∀ j → j ℕ.< n → _) ⊎ (Σ[ j ∈ ℕ ] (j ℕ.< n × _)) → _
    step _        (inj₂ (j , j<n , q)) = inj₂ (j , ℕP.m≤n⇒m≤1+n j<n , q)
    step (inj₂ q) (inj₁ _)             = inj₂ (n , ℕP.n<1+n n , q)
    step (inj₁ p) (inj₁ all)           = inj₁ (λ j j<sn → split j (ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-pred j<sn)))
      where
      split : ∀ j → j ℕ.< n ⊎ j ≡ n → _
      split j (inj₁ j<n)    = all j j<n
      split j (inj₂ ≡.refl) = p

-- g is onto [N], or misses some j < N.
hits? : ∀ N g → Hits N g ⊎ Σ[ j ∈ ℕ ] (j ℕ.< N × (∀ i → i ℕ.< N → g i ≢ j))
hits? N g = all′ N (λ j → search′ N (λ i → g i ℕP.≟ j))

------------------------------------------------------------------------
-- A surjection of [N] is a permutation

private
  -- An injection h of [N] into itself is onto: otherwise, punched
  -- out at the missed value, it maps [N] into [N − 1] injectively.
  onto : ∀ N (h : ℕ → ℕ) → (∀ j → j ℕ.< N → h j ℕ.< N) →
         (∀ j j′ → j ℕ.< N → j′ ℕ.< N → h j ≡ h j′ → j ≡ j′) →
         ∀ k → k ℕ.< N → Σ[ j ∈ ℕ ] (j ℕ.< N × h j ≡ k)
  onto N h h< inj k k<N = found (search′ N (λ j → h j ℕP.≟ k))
    where
    found : (Σ[ j ∈ ℕ ] (j ℕ.< N × h j ≡ k)) ⊎ (∀ j → j ℕ.< N → h j ≢ k) → Σ[ j ∈ ℕ ] (j ℕ.< N × h j ≡ k)
    found (inj₁ p)    = p
    found (inj₂ none) = ⊥-elim (absurd N h< inj k<N none)
      where
      absurd : ∀ N {h : ℕ → ℕ} → (∀ j → j ℕ.< N → h j ℕ.< N) →
               (∀ j j′ → j ℕ.< N → j′ ℕ.< N → h j ≡ h j′ → j ≡ j′) →
               ∀ {k} → k ℕ.< N → (∀ j → j ℕ.< N → h j ≢ k) → ⊥
      absurd (suc n) {h} h< inj {k} k<N none = clash (FinP.pigeonhole (ℕP.n<1+n n) f)
        where
        kF : Fin (suc n)
        kF = fromℕ< k<N

        hF : Fin (suc n) → Fin (suc n)
        hF i = fromℕ< (h< (toℕ i) (FinP.toℕ<n i))

        toℕ-hF : ∀ i → toℕ (hF i) ≡ h (toℕ i)
        toℕ-hF i = FinP.toℕ-fromℕ< (h< (toℕ i) (FinP.toℕ<n i))

        neq : ∀ i → kF ≢ hF i
        neq i e = none (toℕ i) (FinP.toℕ<n i)
                    (≡.trans (≡.sym (toℕ-hF i)) (≡.trans (≡.cong toℕ (≡.sym e)) (FinP.toℕ-fromℕ< k<N)))

        f : Fin (suc n) → Fin n
        f i = punchOut (neq i)

        clash : Σ[ i ∈ Fin (suc n) ] Σ[ j ∈ Fin (suc n) ] (i Fin.< j × f i ≡ f j) → ⊥
        clash (i , j , i<j , fi≡fj) =
          ℕP.<-irrefl (inj (toℕ i) (toℕ j) (FinP.toℕ<n i) (FinP.toℕ<n j) hij) i<j
          where
          hij : h (toℕ i) ≡ h (toℕ j)
          hij = ≡.trans (≡.sym (toℕ-hF i))
                  (≡.trans (≡.cong toℕ (FinP.punchOut-injective (neq i) (neq j) fi≡fj)) (toℕ-hF j))

  Found : ℕ → (ℕ → ℕ) → ℕ → Set
  Found N g j = (Σ[ i ∈ ℕ ] (i ℕ.< N × g i ≡ j)) ⊎ (∀ i → i ℕ.< N → g i ≢ j)

  choose : ∀ N g j → Found N g j → ℕ
  choose N g j (inj₁ (i , _)) = i
  choose N g j (inj₂ _)       = 0

  choose-spec : ∀ N g j → Hits N g → j ℕ.< N → (s : Found N g j) →
                (choose N g j s ℕ.< N) × (g (choose N g j s) ≡ j)
  choose-spec N g j hit j<N (inj₁ (i , i<N , e)) = i<N , e
  choose-spec N g j hit j<N (inj₂ none) =
    ⊥-elim (none (proj₁ (hit j j<N)) (proj₁ (proj₂ (hit j j<N))) (proj₂ (proj₂ (hit j j<N))))

  pickInv : ∀ N g → ℕ → ℕ
  pickInv N g j = choose N g j (search′ N (λ i → g i ℕP.≟ j))

  pickInv-spec : ∀ N g (hit : Hits N g) j → j ℕ.< N → (pickInv N g j ℕ.< N) × (g (pickInv N g j) ≡ j)
  pickInv-spec N g hit j j<N = choose-spec N g j hit j<N (search′ N (λ i → g i ℕP.≟ j))

perm : ∀ N g → (∀ i → i ℕ.< N → g i ℕ.< N) → Hits N g → IsPerm N g
perm N g g< hit = record
  { inv      = h
  ; maps     = g<
  ; inv-maps = λ j j<N → proj₁ (pickInv-spec N g hit j j<N)
  ; σ∘inv    = λ j j<N → proj₂ (pickInv-spec N g hit j j<N)
  ; inv∘σ    = left
  }
  where
  h = pickInv N g

  h-inj : ∀ j j′ → j ℕ.< N → j′ ℕ.< N → h j ≡ h j′ → j ≡ j′
  h-inj j j′ j<N j′<N e =
    ≡.trans (≡.sym (proj₂ (pickInv-spec N g hit j j<N)))
            (≡.trans (≡.cong g e) (proj₂ (pickInv-spec N g hit j′ j′<N)))

  left : ∀ i → i ℕ.< N → h (g i) ≡ i
  left i i<N = ≡.trans (≡.cong h gi≡j) hj≡i
    where
    o = onto N h (λ j j<N → proj₁ (pickInv-spec N g hit j j<N)) h-inj i i<N
    j = proj₁ o
    hj≡i = proj₂ (proj₂ o)

    gi≡j : g i ≡ j
    gi≡j = ≡.trans (≡.cong g (≡.sym hj≡i)) (proj₂ (pickInv-spec N g hit j (proj₁ (proj₂ o))))
