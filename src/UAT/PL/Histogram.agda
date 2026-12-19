{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Symmetric targets through soft histograms (UAT.md, phase 4, step 3):
-- every uniformly continuous symmetric f of N elements of [l, u] is
-- within 1/[1+ n ] of ρ (Σᵢ φ xᵢ), with φ piecewise linear and ρ uniformly
-- continuous: the deep-sets form, with no polynomials.
--
--   σ k w          the soft indicator of w ≤ k: 1 for w ≤ k, 0 for
--                  w ≥ k + 1, linear between (a clamp of k + 1 − w)
--   Cnt k s        Σ over the list s of naturals of σ k: the number of
--                  entries ≤ k
--   ostat          in a sorted list s, the j-th entry is
--                  Σₖ<K σ j (Cnt k s): the k with at most j entries ≤ k
--                  are those below s j
--
-- On the grid t a = l + a·h, h = 1/S, with z y = (y − l)·S:
--
--   φ k y          σ k (z y), a soft count of y ≤ t k
--   decode C j     (l + h·Σₖ σ j (C k)) ⊓ u, the j-th order statistic
--                  read off the histogram C
--   histogram      f x is within 1/[1+ n ] of f (decode (Σᵢ φ (x i))):
--                  quantise x to grid points m (under ¬¬), sort m (stdlib's
--                  verified sort on ℕ lists; f is symmetric), and read the
--                  sorted grid points off the exact histogram of m, which
--                  is within N of that of x in ℓ¹ (each element moves one
--                  soft count by at most 1)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.PL.Histogram
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; map; applyUpTo; length)
open import Data.List.Properties using (length-map; length-applyUpTo)
open import Data.List.Relation.Unary.All using (All; []; _∷_) renaming (map to All-map)
open import Data.List.Relation.Unary.All.Properties using (applyUpTo⁺₁)
open import Data.List.Relation.Unary.Linked using (Linked; []; [-]; _∷_; tail)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (All-resp-↭; map⁺; ↭-length)
import Data.List.Sort ℕP.≤-decTotalOrder as Sort
open import Data.Product.Base using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Negation using (¬_)
open import Data.Empty using (⊥)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
open import Relation.Binary.Bundles using (Setoid)

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (⊔-cong; ⊓-cong; y≤x⊔y; x⊓y≤y)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb)
open import Data.Real.Abstract.Field.Properties F
  using (+-mono-≤; +-mono-≤ˡ; *-mono-≤-nonneg; 0≤+0≤; -‿anti-≤)
open import Data.Real.Abstract.Field.Abs F L
  using (∣_∣; ∣+∣≤; ∣*∣≤; ∣∣≤-nonneg; ∣∣≤-intro; 0≤bound; ∣x-y∣≈∣y-x∣; 0≤*0≤; ∣∣≤-resp-≈;
         ≤⇒0≤-; 0≤-⇒≤)
open import Upstream.Field.Properties F using (≤⇒-≤0)
open import Upstream.Field.Abs F L using (≈0⇒∣∣≤; ∣x-t⊓u∣≤; ∣x⊓u-y⊓u∣≤; ∣x⊔u-y⊔u∣≤)
open import Upstream.Lattice.Properties L using (x≤y⇒x⊓y≈x; y≤x⇒x⊓y≈y; x≤y⇒x⊔y≈y; y≤x⇒x⊔y≈x)
open import Upstream.Order.Properties isPseudoOrder using (≤⊎>-¬¬; ¬¬-≤)
open import Upstream.Series.Base F L using (Σ-swap; δ; Σ-δ)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; fromℕ-*; bound-ℕ; 0≤1/[1+]; 1/[1+]-⊗; 1/[1+]-half)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-split; Σ-zero; Σ--; Σ-nonneg; Σ-mono<; Σ-∣∣≤)

open import UAT.Base F L using (Point; _∈ᴮ[_,_]; Close; Within; IsUniformlyContinuousᴮ; listPt; Symmetric)
open import UAT.Family using (_∷ᶠ_)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  Sd : Setoid a ℓ
  Sd = record { isEquivalence = isEquivalence }

open import Data.Real.Abstract.Solver.Ring CR
open SetoidReasoning Sd

------------------------------------------------------------------------
-- The soft indicator

clamp : A → A
clamp w = (w ⊔ 0#) ⊓ 1#

clamp-cong : ∀ {w w′} → w ≈ w′ → clamp w ≈ clamp w′
clamp-cong e = ⊓-cong (⊔-cong e refl) refl

clamp-lip : ∀ {w w′ c} → ∣ w - w′ ∣ ≤ c → ∣ clamp w - clamp w′ ∣ ≤ c
clamp-lip h = ∣x⊓u-y⊓u∣≤ (∣x⊔u-y⊔u∣≤ h)

clamp-0 : ∀ {w} → w ≤ 0# → clamp w ≈ 0#
clamp-0 w≤0 = trans (⊓-cong (x≤y⇒x⊔y≈y w≤0) refl) (x≤y⇒x⊓y≈x (<⇒≤ 0<1))

clamp-1 : ∀ {w} → 1# ≤ w → clamp w ≈ 1#
clamp-1 1≤w = trans (⊓-cong (y≤x⇒x⊔y≈x (≤-trans (<⇒≤ 0<1) 1≤w)) refl) (y≤x⇒x⊓y≈y 1≤w)

clamp-nonneg : ∀ w → 0# ≤ clamp w
clamp-nonneg w = ⊓-glb (y≤x⊔y _ _) (<⇒≤ 0<1)

σ : ℕ → A → A
σ k w = clamp (fromℕ (suc k) - w)

σ-cong : ∀ k {w w′} → w ≈ w′ → σ k w ≈ σ k w′
σ-cong k e = clamp-cong (+-cong refl (-‿cong e))

σ-lip : ∀ k {w w′ c} → ∣ w - w′ ∣ ≤ c → ∣ σ k w - σ k w′ ∣ ≤ c
σ-lip k {w} {w′} h =
  clamp-lip (∣∣≤-resp-≈ (solve 3 (λ K w w′ → w′ :- w := (K :- w) :- (K :- w′)) refl (fromℕ (suc k)) w w′)
                        (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ w w′) h))

σ-0 : ∀ k {w} → fromℕ (suc k) ≤ w → σ k w ≈ 0#
σ-0 k le = clamp-0 (≤⇒-≤0 le)

σ-1 : ∀ k {w} → w ≤ fromℕ k → σ k w ≈ 1#
σ-1 k {w} le =
  clamp-1 (≤-respˡ-≈ (solve 1 (λ K → (con (+ 1) :+ K) :- K := con (+ 1)) refl (fromℕ k))
                     (+-mono-≤ˡ (fromℕ (suc k)) (-‿anti-≤ le)))

σ-shift : ∀ j c → σ (suc j) (1# + c) ≈ σ j c
σ-shift j c = clamp-cong (solve 2 (λ J c → (con (+ 1) :+ (con (+ 1) :+ J)) :- (con (+ 1) :+ c) := (con (+ 1) :+ J) :- c)
                               refl (fromℕ j) c)

------------------------------------------------------------------------
-- Counting entries of lists of naturals

q : ℕ → ℕ → A
q k x = σ k (fromℕ x)

q-1 : ∀ {k x} → x ℕ.≤ k → q k x ≈ 1#
q-1 {k} x≤k = σ-1 k (fromℕ-mono-≤ x≤k)

q-0 : ∀ {k x} → k ℕ.< x → q k x ≈ 0#
q-0 {k} k<x = σ-0 k (fromℕ-mono-≤ k<x)

Cnt : ℕ → List ℕ → A
Cnt k []       = 0#
Cnt k (x ∷ xs) = q k x + Cnt k xs

Cnt-↭ : ∀ k {xs ys} → xs ↭ ys → Cnt k xs ≈ Cnt k ys
Cnt-↭ k Perm.refl          = refl
Cnt-↭ k (Perm.prep x p)    = +-cong refl (Cnt-↭ k p)
Cnt-↭ k (Perm.swap x y p)  =
  trans (+-cong refl (+-cong refl (Cnt-↭ k p)))
        (solve 3 (λ a b c → a :+ (b :+ c) := b :+ (a :+ c)) refl (q k x) (q k y) _)
Cnt-↭ k (Perm.trans p₁ p₂) = trans (Cnt-↭ k p₁) (Cnt-↭ k p₂)

Cnt-nonneg : ∀ k xs → 0# ≤ Cnt k xs
Cnt-nonneg k []       = ≤-refl
Cnt-nonneg k (x ∷ xs) = 0≤+0≤ (clamp-nonneg _) (Cnt-nonneg k xs)

-- In a sorted list whose head is above k, no entry is ≤ k.
Cnt-above : ∀ k {x xs} → Linked ℕ._≤_ (x ∷ xs) → k ℕ.< x → Cnt k (x ∷ xs) ≈ 0#
Cnt-above k [-]         k<x = trans (+-cong (q-0 k<x) refl) (+-identityˡ 0#)
Cnt-above k (x≤y ∷ lnk) k<x =
  trans (+-cong (q-0 k<x) (Cnt-above k lnk (ℕP.<-≤-trans k<x x≤y))) (+-identityˡ 0#)

Cnt-above-tail : ∀ k {x xs} → Linked ℕ._≤_ (x ∷ xs) → k ℕ.< x → Cnt k xs ≈ 0#
Cnt-above-tail k [-]         k<x = refl
Cnt-above-tail k (x≤y ∷ lnk) k<x = Cnt-above k lnk (ℕP.<-≤-trans k<x x≤y)

lookupD : List ℕ → ℕ → ℕ
lookupD []       _       = 0
lookupD (x ∷ xs) zero    = x
lookupD (x ∷ xs) (suc j) = lookupD xs j

lookupD-All : ∀ {p} {P : ℕ → Set p} {xs} → All P xs → ∀ j → j ℕ.< length xs → P (lookupD xs j)
lookupD-All (px ∷ _)  zero    _         = px
lookupD-All (_ ∷ pxs) (suc j) (s≤s j<n) = lookupD-All pxs j j<n

-- Σₖ<K [k < x] = x for x ≤ K, with [k < x] = 1 − q k x.
sum-below : ∀ x K → x ℕ.≤ K → (Σ[< K ] (λ k → 1# - q k x)) ≈ fromℕ x
sum-below zero    K       _         =
  trans (Σ-cong K (λ k → trans (+-cong refl (-‿cong (q-1 {k} z≤n))) (-‿inverseʳ 1#))) (Σ-zero K)
sum-below (suc x) (suc K) (s≤s x≤K) =
  trans (Σ-split (λ k → 1# - q k (suc x)) 1 K)
  (trans (+-cong first (trans (Σ-cong K (λ k → +-cong refl (-‿cong (σ-shift k (fromℕ x))))) (sum-below x K x≤K)))
         refl)
  where
  first : (0# + (1# - q 0 (suc x))) ≈ 1#
  first = trans (+-cong refl (+-cong refl (-‿cong (q-0 {0} {suc x} (s≤s z≤n)))))
                (solve 0 (con (+ 0) :+ (con (+ 1) :- con (+ 0)) := con (+ 1)) refl)

-- The order statistic, read off the counts.
ostat : ∀ K s → Linked ℕ._≤_ s → All (ℕ._≤ K) s → ∀ j → j ℕ.< length s →
        (Σ[< K ] (λ k → σ j (Cnt k s))) ≈ fromℕ (lookupD s j)
ostat K (x ∷ s) lnk (x≤K ∷ _) zero _ =
  trans (Σ-cong K term) (sum-below x K x≤K)
  where
  term : ∀ k → σ 0 (Cnt k (x ∷ s)) ≈ (1# - q k x)
  term k = go (ℕP.≤-<-connex x k)
    where
    go : x ℕ.≤ k ⊎ k ℕ.< x → σ 0 (Cnt k (x ∷ s)) ≈ (1# - q k x)
    go (inj₁ x≤k) =
      trans (σ-0 0 (≤-respʳ-≈ (+-cong (sym (q-1 x≤k)) refl) (+-mono-≤ˡ 1# (Cnt-nonneg k s))))
            (sym (trans (+-cong refl (-‿cong (q-1 x≤k))) (-‿inverseʳ 1#)))
    go (inj₂ k<x) =
      trans (σ-1 0 (≤-respˡ-≈ (sym (Cnt-above k lnk k<x)) ≤-refl))
            (sym (trans (+-cong refl (-‿cong (q-0 k<x)))
                        (solve 0 (con (+ 1) :- con (+ 0) := con (+ 1)) refl)))
ostat K (x ∷ s) lnk (_ ∷ all) (suc j) (s≤s j<n) =
  trans (Σ-cong K term) (ostat K s (tail lnk) all j j<n)
  where
  term : ∀ k → σ (suc j) (Cnt k (x ∷ s)) ≈ σ j (Cnt k s)
  term k = go (ℕP.≤-<-connex x k)
    where
    go : x ℕ.≤ k ⊎ k ℕ.< x → σ (suc j) (Cnt k (x ∷ s)) ≈ σ j (Cnt k s)
    go (inj₁ x≤k) = trans (σ-cong (suc j) (+-cong (q-1 x≤k) refl)) (σ-shift j (Cnt k s))
    go (inj₂ k<x) =
      trans (σ-1 (suc j) (≤-respˡ-≈ (sym (Cnt-above k lnk k<x)) (0≤fromℕ (suc j))))
            (sym (σ-1 j (≤-respˡ-≈ (sym (Cnt-above-tail k lnk k<x)) (0≤fromℕ j))))

------------------------------------------------------------------------
-- Lists of grid indices

listPt-upTo : ∀ (g : ℕ → A) (m : ℕ → ℕ) N i → i ℕ.< N → listPt (map g (applyUpTo m N)) i ≡ g (m i)
listPt-upTo g m (suc N) zero    _         = ≡.refl
listPt-upTo g m (suc N) (suc i) (s≤s i<N) = listPt-upTo g (λ j → m (suc j)) N i i<N

listPt-map : ∀ (g : ℕ → A) xs j → j ℕ.< length xs → listPt (map g xs) j ≡ g (lookupD xs j)
listPt-map g (x ∷ xs) zero    _         = ≡.refl
listPt-map g (x ∷ xs) (suc j) (s≤s j<n) = listPt-map g xs j j<n

Cnt-upTo : ∀ k (m : ℕ → ℕ) N → Cnt k (applyUpTo m N) ≈ (Σ[< N ] (λ i → q k (m i)))
Cnt-upTo k m zero    = refl
Cnt-upTo k m (suc N) =
  trans (+-cong refl (Cnt-upTo k (λ i → m (suc i)) N))
        (sym (trans (Σ-split (λ i → q k (m i)) 1 N) (+-cong (+-identityˡ _) refl)))

------------------------------------------------------------------------
-- Sums

δ-nonneg : ∀ i j → 0# ≤ δ i j
δ-nonneg zero    zero    = <⇒≤ 0<1
δ-nonneg zero    (suc j) = ≤-refl
δ-nonneg (suc i) zero    = ≤-refl
δ-nonneg (suc i) (suc j) = δ-nonneg i j

δ-diag : ∀ i → δ i i ≈ 1#
δ-diag zero    = refl
δ-diag (suc i) = δ-diag i

row-sum : ∀ x K → x ℕ.< K → (Σ[< K ] δ x) ≤ 1#
row-sum x K x<K =
  ≤-respʳ-≈ (Σ-δ K x (λ _ → 1#) x<K) (≤-respˡ-≈ (Σ-cong K (λ j → *-identityʳ (δ x j))) ≤-refl)

Σ-1 : ∀ n → (Σ[< n ] (λ _ → 1#)) ≈ fromℕ n
Σ-1 zero    = refl
Σ-1 (suc n) = trans (+-cong (Σ-1 n) refl) (+-comm (fromℕ n) 1#)

------------------------------------------------------------------------
-- Quantising: a grid cell for each coordinate, under ¬¬

Cell : ℕ → A → ℕ → Set _
Cell K v x = (x ℕ.≤ K) × (fromℕ x ≤ v) × (v ≤ fromℕ (suc x))

cell : ∀ K {v} → 0# ≤ v → v ≤ fromℕ (suc K) → ¬ ¬ (Σ[ x ∈ ℕ ] Cell K v x)
cell zero    0≤v v≤1 ¬c = ¬c (0 , z≤n , 0≤v , v≤1)
cell (suc K) {v} 0≤v v≤ ¬c = ≤⊎>-¬¬ v (fromℕ (suc K)) go
  where
  go : v ≤ fromℕ (suc K) ⊎ fromℕ (suc K) < v → ⊥
  go (inj₁ le) = cell K 0≤v le (λ { (x , x≤ , lo , hi) → ¬c (x , ℕP.m≤n⇒m≤1+n x≤ , lo , hi) })
  go (inj₂ gt) = ¬c (suc K , ℕP.≤-refl , <⇒≤ gt , v≤)

cells : ∀ K N (v : ℕ → A) → (∀ i → i ℕ.< N → (0# ≤ v i) × (v i ≤ fromℕ (suc K))) →
        ¬ ¬ (Σ[ m ∈ (ℕ → ℕ) ] (∀ i → i ℕ.< N → Cell K (v i) (m i)))
cells K zero    v b ¬c = ¬c ((λ _ → 0) , λ i ())
cells K (suc N) v b ¬c =
  cell K (proj₁ (b 0 (s≤s z≤n))) (proj₂ (b 0 (s≤s z≤n))) (λ { (x , cx) →
    cells K N (λ i → v (suc i)) (λ i i<N → b (suc i) (s≤s i<N)) (λ { (m , cm) →
      ¬c ((x ∷ᶠ m) , λ { zero _ → cx ; (suc i) (s≤s i<N) → cm i i<N }) }) })

-- A value in [x, x + 1] is within 1 of x.
unit-gap : ∀ {x v} → fromℕ x ≤ v → v ≤ fromℕ (suc x) → ∣ v - fromℕ x ∣ ≤ 1#
unit-gap {x} {v} lo hi =
  ∣∣≤-intro (≤-respʳ-≈ (solve 1 (λ X → (con (+ 1) :+ X) :- X := con (+ 1)) refl (fromℕ x))
                       (+-mono-≤ (- fromℕ x) hi))
            (≤-trans (≤-respˡ-≈ (solve 2 (λ X v → X :- v := :- (v :- X)) refl (fromℕ x) v) (≤⇒-≤0 lo))
                     (<⇒≤ 0<1))

-- One element in the cell of x moves only the x-th soft count, by at
-- most 1.
cell-row : ∀ {x v} → fromℕ x ≤ v → v ≤ fromℕ (suc x) → ∀ k → ∣ σ k v - q k x ∣ ≤ δ x k
cell-row {x} {v} lo hi k = go (ℕP.<-cmp k x)
  where
  go : _ → ∣ σ k v - q k x ∣ ≤ δ x k
  go (tri< k<x _ _) =
    ≈0⇒∣∣≤ (trans (+-cong (σ-0 k (≤-trans (fromℕ-mono-≤ k<x) lo)) (-‿cong (q-0 k<x))) (-‿inverseʳ 0#))
           (δ-nonneg x k)
  go (tri≈ _ k≡x _) =
    ≡.subst (λ k → ∣ σ k v - q k x ∣ ≤ δ x k) (≡.sym k≡x)
      (≤-respʳ-≈ (sym (δ-diag x)) (σ-lip x (unit-gap {x} lo hi)))
  go (tri> _ _ x<k) =
    ≈0⇒∣∣≤ (trans (+-cong (σ-1 k (≤-trans hi (fromℕ-mono-≤ x<k))) (-‿cong (q-1 (ℕP.<⇒≤ x<k))))
                  (-‿inverseʳ 1#))
           (δ-nonneg x k)

------------------------------------------------------------------------
-- The representation

-- The features: φᴴ k y is the soft count of y ≤ t k on the grid
-- t k = l + k/S, S = S′ + 1.
φᴴ : A → ℕ → ℕ → A → A
φᴴ l S′ k y = σ k ((y - l) * fromℕ (suc S′))

histᴴ : A → ℕ → ℕ → Point → ℕ → A
histᴴ l S′ N x k = Σ[< N ] (λ i → φᴴ l S′ k (x i))

-- The order statistics read off a histogram of K counts.
decodeᴴ : A → A → ℕ → ℕ → (ℕ → A) → Point
decodeᴴ l u S′ K C j = (l + (1/[1+ S′ ] * (Σ[< K ] (λ k → σ j (C k))))) ⊓ u

histogram : IsArchimedean → ∀ N l u (f : Point → A) →
            IsUniformlyContinuousᴮ N (λ _ → l) (λ _ → u) f → Symmetric N f →
            ∀ n → Σ[ S′ ∈ ℕ ] Σ[ K ∈ ℕ ]
              Within N n (λ _ → l) (λ _ → u) f (λ x → f (decodeᴴ l u S′ (suc K) (histᴴ l S′ N x)))
histogram arch N l u f uc symm n = S′ , K , within
  where
  open IsUniformlyContinuousᴮ uc
  e  = n ⊗ 1
  δw = 1/[1+ ω e ]
  S′ = ω e ⊗ N
  S  = fromℕ (suc S′)
  h  = 1/[1+ S′ ]
  W  = proj₁ (bound-ℕ arch (u - l))
  K  = W ℕ.* suc S′
  Kf = suc K

  0≤h = 0≤1/[1+] S′
  0≤S = 0≤fromℕ (suc S′)

  Nh≤ : (h * fromℕ N) ≤ δw
  Nh≤ = ≤-respˡ-≈ (*-comm (fromℕ N) h)
          (≤-respʳ-≈ (1/[1+]-⊗ (ω e) N) (*-mono-≤-nonneg 0≤h (fromℕ-mono-≤ (ℕP.n≤1+n N))))

  h≤ : h ≤ δw
  h≤ = ≤-respʳ-≈ (1/[1+]-⊗ (ω e) N)
         (≤-respˡ-≈ (trans (*-cong (+-identityʳ 1#) refl) (*-identityˡ h))
           (*-mono-≤-nonneg 0≤h (fromℕ-mono-≤ (s≤s (z≤n {N})))))

  t : ℕ → A
  t x = l + (fromℕ x * h)

  z : A → A
  z y = (y - l) * S

  l≤t : ∀ x → l ≤ t x
  l≤t x = ≤-respˡ-≈ (+-identityʳ l) (+-mono-≤ˡ l (0≤*0≤ (0≤fromℕ x) 0≤h))

  -- x − t a = (z x − a)·h
  gap : ∀ y x → (y - t x) ≈ ((z y - fromℕ x) * h)
  gap y x =
    trans (+-cong (sym back) refl)
          (solve 4 (λ l Z X h → (l :+ (Z :* h)) :- (l :+ (X :* h)) := (Z :- X) :* h) refl l (z y) (fromℕ x) h)
    where
    back : (l + (z y * h)) ≈ y
    back = trans (solve 4 (λ l y S h → l :+ (((y :- l) :* S) :* h) := l :+ ((y :- l) :* (S :* h))) refl l y S h)
                 (trans (+-cong refl (*-cong refl (1/[1+]-inverse S′)))
                        (solve 2 (λ l y → l :+ ((y :- l) :* con (+ 1)) := y) refl l y))

  within : Within N n (λ _ → l) (λ _ → u) f (λ x → f (decodeᴴ l u S′ Kf (histᴴ l S′ N x)))
  within x x∈ = ¬¬-≤ (cells K N (λ i → z (x i)) zb) (λ { (m , mc) → bound m mc })
    where
    lo : ∀ i → i ℕ.< N → l ≤ x i
    lo i i<N = _∈[_,_].lo (x∈ i i<N)

    hi : ∀ i → i ℕ.< N → x i ≤ u
    hi i i<N = _∈[_,_].hi (x∈ i i<N)

    zb : ∀ i → i ℕ.< N → (0# ≤ z (x i)) × (z (x i) ≤ fromℕ (suc K))
    zb i i<N =
      0≤*0≤ (≤⇒0≤- (lo i i<N)) 0≤S ,
      ≤-trans (*-mono-≤-nonneg 0≤S (≤-trans (+-mono-≤ (- l) (hi i i<N)) (proj₂ (bound-ℕ arch (u - l)))))
              (≤-respˡ-≈ (fromℕ-* W (suc S′)) (fromℕ-mono-≤ (ℕP.n≤1+n K)))

    Cx = histᴴ l S′ N x
    dec = decodeᴴ l u S′ Kf Cx

    bound : (m : ℕ → ℕ) → (∀ i → i ℕ.< N → Cell K (z (x i)) (m i)) →
            ∣ f x - f dec ∣ ≤ 1/[1+ n ]
    bound m mc =
      ∣∣≤-resp-≈ split (≤-respʳ-≈ (1/[1+]-half n) (∣+∣≤ E1 (∣∣≤-resp-≈ (+-cong (sym symeq) refl) E3)))
      where
      ms = applyUpTo m N
      s  = Sort.sort ms
      s↭ : ms ↭ s
      s↭ = ↭-sym (Sort.sort-↭ ms)
      lenS : length s ≡ N
      lenS = ≡.trans (≡.sym (↭-length s↭)) (length-applyUpTo m N)

      p₁ = listPt (map t ms)
      p₂ = listPt (map t s)

      cl : ∀ i → i ℕ.< N → fromℕ (m i) ≤ z (x i)
      cl i i<N = proj₁ (proj₂ (mc i i<N))

      ch : ∀ i → i ℕ.< N → z (x i) ≤ fromℕ (suc (m i))
      ch i i<N = proj₂ (proj₂ (mc i i<N))

      t≤x : ∀ i → i ℕ.< N → t (m i) ≤ x i
      t≤x i i<N = 0≤-⇒≤ (≤-respʳ-≈ (sym (gap (x i) (m i))) (0≤*0≤ (≤⇒0≤- (cl i i<N)) 0≤h))

      P : ℕ → Set _
      P x = (x ℕ.≤ K) × (t x ≤ u)

      all-s : All P s
      all-s = All-resp-↭ s↭ (applyUpTo⁺₁ m N (λ {i} i<N → proj₁ (mc i i<N) , ≤-trans (t≤x i i<N) (hi i i<N)))

      -- x and the grid points m
      E1 : ∣ f x - f p₁ ∣ ≤ 1/[1+ e ]
      E1 = est e x p₁ x∈ p₁∈ close
        where
        p₁∈ : _∈ᴮ[_,_] {N} p₁ (λ _ → l) (λ _ → u)
        p₁∈ i i<N = ≡.subst (_∈[ l , u ]) (≡.sym (listPt-upTo t m N i i<N))
                      (mk∈ (l≤t (m i)) (≤-trans (t≤x i i<N) (hi i i<N)))

        close : Close N δw x p₁
        close i i<N =
          ≡.subst (λ y → ∣ x i - y ∣ ≤ δw) (≡.sym (listPt-upTo t m N i i<N))
            (≤-trans (∣∣≤-resp-≈ (sym (gap (x i) (m i)))
                       (≤-respʳ-≈ (*-identityˡ h) (∣*∣≤ (unit-gap {m i} (cl i i<N) (ch i i<N)) (∣∣≤-nonneg 0≤h))))
                     h≤)

      -- the grid points m, sorted
      symeq : f p₁ ≈ f p₂
      symeq = symm (map t ms) (map t s) (≡.trans (length-map t ms) (length-applyUpTo m N)) (map⁺ t s↭)

      -- the soft counts of x and of m
      Q : ℕ → A
      Q k = Σ[< N ] (λ i → q k (m i))

      D1 : (Σ[< Kf ] (λ k → ∣ Cx k - Q k ∣)) ≤ fromℕ N
      D1 = ≤-trans (Σ-mono< Kf (λ k _ → ∣∣≤-resp-≈ (Σ-- _ _ N) (Σ-∣∣≤ _ N)))
             (≤-respˡ-≈ (sym (Σ-swap (λ k i → ∣ φᴴ l S′ k (x i) - q k (m i) ∣) Kf N))
               (≤-trans (Σ-mono< N (λ i i<N →
                           ≤-trans (Σ-mono< Kf (λ k _ → cell-row {m i} (cl i i<N) (ch i i<N) k))
                                   (row-sum (m i) Kf (s≤s (proj₁ (mc i i<N))))))
                        (≤-respʳ-≈ (Σ-1 N) ≤-refl)))

      A′ B′ : ℕ → A
      A′ j = Σ[< Kf ] (λ k → σ j (Cx k))
      B′ j = Σ[< Kf ] (λ k → σ j (Q k))

      D2 : ∀ j → ∣ A′ j - B′ j ∣ ≤ fromℕ N
      D2 j = ∣∣≤-resp-≈ (Σ-- _ _ Kf)
               (≤-trans (Σ-∣∣≤ _ Kf) (≤-trans (Σ-mono< Kf (λ k _ → σ-lip j ≤-refl)) D1))

      B≈ : ∀ j → j ℕ.< length s → B′ j ≈ fromℕ (lookupD s j)
      B≈ j j< =
        trans (Σ-cong Kf (λ k → σ-cong j (trans (sym (Cnt-upTo k m N)) (Cnt-↭ k s↭))))
              (ostat Kf s (Sort.sort-↗ ms) (All-map (λ px → ℕP.m≤n⇒m≤1+n (proj₁ px)) all-s) j j<)

      -- the sorted grid points and the decoded histogram of x
      E3 : ∣ f p₂ - f dec ∣ ≤ 1/[1+ e ]
      E3 = est e p₂ dec p₂∈ dec∈ close
        where
        len< : ∀ j → j ℕ.< N → j ℕ.< length s
        len< j j<N = ≡.subst (j ℕ.<_) (≡.sym lenS) j<N

        p₂∈ : _∈ᴮ[_,_] {N} p₂ (λ _ → l) (λ _ → u)
        p₂∈ j j<N = ≡.subst (_∈[ l , u ]) (≡.sym (listPt-map t s j (len< j j<N)))
                      (mk∈ (l≤t (lookupD s j)) (proj₂ (lookupD-All all-s j (len< j j<N))))

        dec∈ : _∈ᴮ[_,_] {N} dec (λ _ → l) (λ _ → u)
        dec∈ j j<N =
          mk∈ (⊓-glb (≤-respˡ-≈ (+-identityʳ l)
                        (+-mono-≤ˡ l (0≤*0≤ 0≤h (Σ-nonneg Kf (λ k → clamp-nonneg _)))))
                     (≤-trans (lo j j<N) (hi j j<N)))
              (x⊓y≤y _ _)

        close : Close N δw p₂ dec
        close j j<N =
          ≡.subst (λ y → ∣ y - dec j ∣ ≤ δw) (≡.sym (listPt-map t s j (len< j j<N)))
            (∣x-t⊓u∣≤ (proj₂ (lookupD-All all-s j (len< j j<N)))
              (≤-trans
                (∣∣≤-resp-≈ (solve 4 (λ l h X Y → h :* (X :- Y) := (l :+ (X :* h)) :- (l :+ (h :* Y)))
                                   refl l h (fromℕ (lookupD s j)) (A′ j))
                  (∣*∣≤ (∣∣≤-nonneg 0≤h)
                        (∣∣≤-resp-≈ (+-cong (B≈ j (len< j j<N)) refl)
                          (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (A′ j) (B′ j)) (D2 j)))))
                Nh≤))

      split : ((f x - f p₁) + (f p₁ - f dec)) ≈ (f x - f dec)
      split = solve 3 (λ a b c → (a :- b) :+ (b :- c) := a :- c) refl (f x) (f p₁) (f dec)
