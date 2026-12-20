{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Piecewise-linear interpolation on a grid over a box (UAT.md, phase 3,
-- step 2): the Freudenthal hat functions, their partition of unity and
-- the interpolation error.
--
-- Vertices are families v : ℕ → ℕ; Σᵛ d K sums over the vertices with
-- v i < K for i < d, one coordinate at a time (Σᵛ).
--
-- Cuts.  Given grid points T i k for each coordinate i, vertex v picks
-- the cell [T i (v i), T i (v i + 1)) of every coordinate, and
--
--   cut d T v a b = length of [a, b) ∩ ⋂ᵢ<d [T i (v i), T i (v i + 1))
--                 = (hi − lo) ⊔ 0,  lo = a ⊔ maxᵢ T i (v i),
--                                   hi = b ⊓ minᵢ T i (v i + 1)
--
-- Σᵛ-cut: when every coordinate's grid is monotone and covers [a, b],
-- the cuts split the length of [a, b).  By induction on d: the first
-- coordinate's cell shrinks [a, b), the induction hypothesis adds up
-- the remaining coordinates, and the first coordinate's cells add up
-- by telescoping (Upstream.Series.Base.Σ-cut-length).  No sorting of
-- coordinates is needed.
--
-- Hats.  On the grid t i k = l i + k·h (h = 1/[1+ M ], s = 1 + M) take
-- T i k = t i k − x i and [a, b) = [0, h):
--
--   hat v x = s · cut d T v 0 h
--           = s · ((h ⊓ minᵢ (t i (v i + 1) − x i)) − (0 ⊔ maxᵢ (t i (v i) − x i))) ⊔ 0
--
-- which is the Freudenthal (Kuhn) hat at vertex v: with τ ranging over
-- [0, h), hat v x is s times the length of the τ for which x + τ·(1,…,1)
-- lies in the cube at v.  Hence
--
--   hat-nonneg  0 ≤ hat v x
--   pt∈         the clamped vertex pt v lies in the box (if the box has a point)
--   Σᵛ-hat      Σᵥ hat v x = 1 on the box, when the grid reaches past u
--   hat-near    0 < cut ⇒ x is within h of the vertex (in each coordinate)
--   bound       ∣ F − Σᵥ hat v x · val v ∣ ≤ ε, when ∣ F − val v ∣ ≤ ε for
--               every v whose clamped vertex t v ⊓ u is within h of x
--
-- As in UAT.PL.Interval, the vertices are clamped into the box (pt) so
-- that the target can be sampled there.  The split "hat v x = 0 or
-- hat v x > 0" is made under a double negation, inside a ≤ goal.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.PL.Lattice
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (Equivalence)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F using (x<y⇔0<y-x; +-mono-≤; +-mono-≤ˡ)
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open IsPseudoOrderedLattice L using (⊔-cong; ⊔-<-split; x≤x⊔y; y≤x⊔y; x⊓y≤x; x⊓y≤y)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-*ˡ; Σ--; Σ-+; Σ-mono<; Σ-∣∣≤)

open import Upstream.Field.Properties F using (≤⇒-≤0)
open import Upstream.Field.Abs F L using (∣x-t⊓u∣≤)
open import Upstream.Lattice.Properties L using (y≤x⇒x⊔y≈x)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub; ⊓-glb)
open import Upstream.Order.Properties isPseudoOrder using (≤⊎>-¬¬; ¬¬-≤)
open import Upstream.Series.Base F L using (Σ-cut-length)

open import UAT.Base F L using (Point; _∈ᴮ[_,_]; Close)
open import UAT.Family using (_∷ᶠ_)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Sums over vertices

Vertex : Set
Vertex = ℕ → ℕ

-- Σᵛ d K f: f summed over the vertices with v i < K for i < d (and
-- v i = 0 for i ≥ d), the first coordinate outermost.
Σᵛ : ℕ → ℕ → (Vertex → A) → A
Σᵛ zero    K f = f (λ _ → 0)
Σᵛ (suc d) K f = Σ[< K ] λ k → Σᵛ d K (λ v → f (k ∷ᶠ v))

Σᵛ-cong : ∀ d K {f g} → (∀ v → f v ≈ g v) → Σᵛ d K f ≈ Σᵛ d K g
Σᵛ-cong zero    K eq = eq _
Σᵛ-cong (suc d) K eq = Σ-cong K (λ k → Σᵛ-cong d K (λ v → eq (k ∷ᶠ v)))

Σᵛ-*ˡ : ∀ d K c f → Σᵛ d K (λ v → c * f v) ≈ (c * Σᵛ d K f)
Σᵛ-*ˡ zero    K c f = refl
Σᵛ-*ˡ (suc d) K c f =
  trans (Σ-cong K (λ k → Σᵛ-*ˡ d K c (λ v → f (k ∷ᶠ v)))) (Σ-*ˡ c _ K)

Σᵛ-- : ∀ d K f g → Σᵛ d K (λ v → f v - g v) ≈ (Σᵛ d K f - Σᵛ d K g)
Σᵛ-- zero    K f g = refl
Σᵛ-- (suc d) K f g =
  trans (Σ-cong K (λ k → Σᵛ-- d K (λ v → f (k ∷ᶠ v)) (λ v → g (k ∷ᶠ v)))) (Σ-- _ _ K)

Σᵛ-+ : ∀ d K f g → Σᵛ d K (λ v → f v + g v) ≈ (Σᵛ d K f + Σᵛ d K g)
Σᵛ-+ zero    K f g = refl
Σᵛ-+ (suc d) K f g =
  trans (Σ-cong K (λ k → Σᵛ-+ d K (λ v → f (k ∷ᶠ v)) (λ v → g (k ∷ᶠ v)))) (Σ-+ _ _ K)

-- Monotone, comparing only the vertices summed over.
Σᵛ-mono< : ∀ d K {f g} → (∀ v → (∀ i → i ℕ.< d → v i ℕ.< K) → f v ≤ g v) → Σᵛ d K f ≤ Σᵛ d K g
Σᵛ-mono< zero    K le = le _ (λ i ())
Σᵛ-mono< (suc d) K le =
  Σ-mono< K (λ k k<K → Σᵛ-mono< d K (λ v hv → le (k ∷ᶠ v) (in-range k<K hv)))
  where
  in-range : ∀ {k v} → k ℕ.< K → (∀ i → i ℕ.< d → v i ℕ.< K) →
             ∀ i → i ℕ.< suc d → (k ∷ᶠ v) i ℕ.< K
  in-range k<K hv zero    _         = k<K
  in-range k<K hv (suc i) (s≤s i<d) = hv i i<d

Σᵛ-mono : ∀ d K {f g} → (∀ v → f v ≤ g v) → Σᵛ d K f ≤ Σᵛ d K g
Σᵛ-mono zero    K le = le _
Σᵛ-mono (suc d) K le = Σ-mono< K (λ k _ → Σᵛ-mono d K (λ v → le (k ∷ᶠ v)))

Σᵛ-∣∣≤ : ∀ d K f → ∣ Σᵛ d K f ∣ ≤ Σᵛ d K (λ v → ∣ f v ∣)
Σᵛ-∣∣≤ zero    K f = ≤-refl
Σᵛ-∣∣≤ (suc d) K f =
  ≤-trans (Σ-∣∣≤ _ K) (Σ-mono< K (λ k _ → Σᵛ-∣∣≤ d K (λ v → f (k ∷ᶠ v))))

------------------------------------------------------------------------
-- Cuts of an interval by one cell per coordinate

Grid : Set a
Grid = ℕ → ℕ → A        -- T i k: the k-th grid point of coordinate i

lo : ℕ → Grid → Vertex → A → A
lo zero    T v x = x
lo (suc d) T v x = lo d (λ i → T (suc i)) (λ i → v (suc i)) (x ⊔ T 0 (v 0))

hi : ℕ → Grid → Vertex → A → A
hi zero    T v y = y
hi (suc d) T v y = hi d (λ i → T (suc i)) (λ i → v (suc i)) (y ⊓ T 0 (suc (v 0)))

cut : ℕ → Grid → Vertex → A → A → A
cut d T v x y = (hi d T v y - lo d T v x) ⊔ 0#

Σᵛ-cut : ∀ d K (T : Grid) {x y} → (∀ i k → T i k ≤ T i (suc k)) →
         (∀ i → i ℕ.< d → T i 0 ≤ x) → (∀ i → i ℕ.< d → y ≤ T i K) →
         Σᵛ d K (λ v → cut d T v x y) ≈ ((y - x) ⊔ 0#)
Σᵛ-cut zero    K T mono T0≤ ≤TK = refl
Σᵛ-cut (suc d) K T {x} {y} mono T0≤ ≤TK =
  trans (Σ-cong K (λ k → Σᵛ-cut d K (λ i → T (suc i)) (λ i → mono (suc i))
                     (λ i i<d → ≤-trans (T0≤ (suc i) (s≤s i<d)) (x≤x⊔y x (T 0 k)))
                     (λ i i<d → ≤-trans (x⊓y≤x y (T 0 (suc k))) (≤TK (suc i) (s≤s i<d)))))
        (Σ-cut-length (T 0) K (mono 0) (T0≤ 0 (s≤s z≤n)) (≤TK 0 (s≤s z≤n)))

-- lo is above x and the cells' lower ends; hi below y and their upper ends.
lo-x : ∀ d T v x → x ≤ lo d T v x
lo-x zero    T v x = ≤-refl
lo-x (suc d) T v x = ≤-trans (x≤x⊔y x (T 0 (v 0))) (lo-x d _ _ _)

lo-T : ∀ d T v x i → i ℕ.< d → T i (v i) ≤ lo d T v x
lo-T (suc d) T v x zero    _         = ≤-trans (y≤x⊔y x (T 0 (v 0))) (lo-x d _ _ _)
lo-T (suc d) T v x (suc i) (s≤s i<d) = lo-T d _ _ _ i i<d

hi-y : ∀ d T v y → hi d T v y ≤ y
hi-y zero    T v y = ≤-refl
hi-y (suc d) T v y = ≤-trans (hi-y d _ _ _) (x⊓y≤x y (T 0 (suc (v 0))))

hi-T : ∀ d T v y i → i ℕ.< d → hi d T v y ≤ T i (suc (v i))
hi-T (suc d) T v y zero    _         = ≤-trans (hi-y d _ _ _) (x⊓y≤y y (T 0 (suc (v 0))))
hi-T (suc d) T v y (suc i) (s≤s i<d) = hi-T d _ _ _ i i<d

-- lo is the least upper bound of x and the T i (v i), hi the greatest
-- lower bound of y and the T i (v i + 1) (UAT.ReLU.Box compares them
-- with balanced trees).
lo-lub : ∀ d T v x {c} → x ≤ c → (∀ i → i ℕ.< d → T i (v i) ≤ c) → lo d T v x ≤ c
lo-lub zero    T v x x≤c h = x≤c
lo-lub (suc d) T v x x≤c h =
  lo-lub d _ _ _ (⊔-lub x≤c (h 0 (s≤s z≤n))) (λ i i<d → h (suc i) (s≤s i<d))

hi-glb : ∀ d T v y {c} → c ≤ y → (∀ i → i ℕ.< d → c ≤ T i (suc (v i))) → c ≤ hi d T v y
hi-glb zero    T v y c≤y h = c≤y
hi-glb (suc d) T v y c≤y h =
  hi-glb d _ _ _ (⊓-glb c≤y (h 0 (s≤s z≤n))) (λ i i<d → h (suc i) (s≤s i<d))

cut-nonneg : ∀ d T v x y → 0# ≤ cut d T v x y
cut-nonneg d T v x y = y≤x⊔y _ 0#

-- A nonempty cut lies in every chosen cell.
cut-support : ∀ d T v x y → 0# < cut d T v x y →
              ∀ i → i ℕ.< d → (T i (v i) < y) ∧ (x < T i (suc (v i)))
cut-support d T v x y 0<cut i i<d =
    ≤-<-trans (lo-T d T v x i i<d) (<-≤-trans lo<hi (hi-y d T v y))
  , ≤-<-trans (lo-x d T v x) (<-≤-trans lo<hi (hi-T d T v y i i<d))
  where
  lo<hi : lo d T v x < hi d T v y
  lo<hi = split (⊔-<-split 0<cut)
    where
    split : 0# < (hi d T v y - lo d T v x) ⊎ 0# < 0# → lo d T v x < hi d T v y
    split (inj₁ p) = Equivalence.from x<y⇔0<y-x p
    split (inj₂ p) = ⊥-elim (asym p p)

------------------------------------------------------------------------
-- Hats on a grid over a box

module Hats (d : ℕ) (l u : Point) (M N : ℕ) where

  -- Vertices per coordinate: 0 … N.  The hypothesis "u i ≤ t i N"
  -- (the grid reaches past u) is taken where needed.
  K : ℕ
  K = suc N

  h s : A
  h = 1/[1+ M ]
  s = fromℕ (suc M)

  s*h : (s * h) ≈ 1#
  s*h = 1/[1+]-inverse M

  0≤h : 0# ≤ h
  0≤h = 0≤1/[1+] M

  0≤s : 0# ≤ s
  0≤s = 0≤fromℕ (suc M)

  t : Grid
  t i k = l i + (fromℕ k * h)

  t-0 : ∀ i → t i 0 ≈ l i
  t-0 i = solve 2 (λ l h → l :+ con (+ 0) :* h := l) refl (l i) h

  t-suc : ∀ i k → t i (suc k) ≈ (t i k + h)
  t-suc i k = solve 3 (λ l fk h → l :+ (con (+ 1) :+ fk) :* h := (l :+ fk :* h) :+ h)
                      refl (l i) (fromℕ k) h

  t-step : ∀ i k → t i k ≤ t i (suc k)
  t-step i k = ≤-respʳ-≈ (sym (t-suc i k))
                 (≤-respˡ-≈ (+-identityʳ (t i k)) (+-mono-≤ˡ (t i k) 0≤h))

  -- The grid relative to x, and the hats.
  T : Point → Grid
  T x i k = t i k - x i

  hat : Vertex → Point → A
  hat v x = s * cut d (T x) v 0# h

  interp : (Vertex → A) → Point → A
  interp val x = Σᵛ d K (λ v → hat v x * val v)

  -- The vertex v, clamped into the box.
  pt : Vertex → Point
  pt v i = t i (v i) ⊓ u i

  hat-nonneg : ∀ v x → 0# ≤ hat v x
  hat-nonneg v x = 0≤*0≤ 0≤s (cut-nonneg d (T x) v 0# h)

  -- A clamped vertex lies in the box, once any point z does (z gives l ≤ u).
  pt∈ : ∀ v {z} → _∈ᴮ[_,_] {d} z l u → _∈ᴮ[_,_] {d} (pt v) l u
  pt∈ v z∈ i i<d = mk∈ (⊓-glb l≤t (≤-trans (_∈[_,_].lo zi∈) (_∈[_,_].hi zi∈))) (x⊓y≤y (t i (v i)) (u i))
    where
    zi∈ = z∈ i i<d
    l≤t : l i ≤ t i (v i)
    l≤t = ≤-respˡ-≈ (+-identityʳ (l i)) (+-mono-≤ˡ (l i) (0≤*0≤ (0≤fromℕ (v i)) 0≤h))

  ----------------------------------------------------------------------
  -- Partition of unity

  Σᵛ-hat : ∀ {x} → _∈ᴮ[_,_] {d} x l u → (∀ i → i ℕ.< d → u i ≤ t i N) →
           Σᵛ d K (λ v → hat v x) ≈ 1#
  Σᵛ-hat {x} x∈ u≤tN =
    trans (Σᵛ-*ˡ d K s (λ v → cut d (T x) v 0# h))
    (trans (*-cong refl (Σᵛ-cut d K (T x) mono T0≤0 h≤TK))
    (trans (*-cong refl h⊔0) s*h))
    where
    mono : ∀ i k → T x i k ≤ T x i (suc k)
    mono i k = +-mono-≤ (- x i) (t-step i k)

    T0≤0 : ∀ i → i ℕ.< d → T x i 0 ≤ 0#
    T0≤0 i i<d = ≤⇒-≤0 (≤-respˡ-≈ (sym (t-0 i)) (_∈[_,_].lo (x∈ i i<d)))

    -- h ≈ (x i + h) − x i ≤ (t i N + h) − x i ≈ t i K − x i
    h≤TK : ∀ i → i ℕ.< d → h ≤ T x i K
    h≤TK i i<d =
      ≤-respˡ-≈ (solve 2 (λ x h → (x :+ h) :- x := h) refl (x i) h)
        (≤-respʳ-≈ (+-cong (sym (t-suc i N)) refl)
          (+-mono-≤ (- x i) (+-mono-≤ h (≤-trans (_∈[_,_].hi (x∈ i i<d)) (u≤tN i i<d)))))

    h⊔0 : ((h - 0#) ⊔ 0#) ≈ h
    h⊔0 = trans (⊔-cong (solve 1 (λ h → h :- con (+ 0) := h) refl h) refl) (y≤x⇒x⊔y≈x 0≤h)

  ----------------------------------------------------------------------
  -- Support: a hat is zero unless x is within h of its vertex

  hat-near : ∀ v x → 0# < cut d (T x) v 0# h → Close d h x (λ i → t i (v i))
  hat-near v x 0<cut i i<d = ∣∣≤-intro (<⇒≤ x-t<h) (<⇒≤ t-x<h)
    where
    sup = cut-support d (T x) v 0# h 0<cut i i<d
    tv = t i (v i)

    t-x<h : (- (x i - tv)) < h
    t-x<h = <-respˡ-≈ (solve 2 (λ x t → t :- x := :- (x :- t)) refl (x i) tv) (proj₁ sup)

    -- 0 < t i (v i + 1) − x i = h − (x i − t i (v i))
    x-t<h : (x i - tv) < h
    x-t<h = Equivalence.from x<y⇔0<y-x
              (<-respʳ-≈ (trans (+-cong (t-suc i (v i)) refl)
                                (solve 3 (λ t h x → (t :+ h) :- x := h :- (x :- t)) refl tv h (x i)))
                         (proj₂ sup))

  ----------------------------------------------------------------------
  -- The interpolation error

  bound : ∀ {x Fx ε} (val : Vertex → A) → _∈ᴮ[_,_] {d} x l u →
          (∀ i → i ℕ.< d → u i ≤ t i N) →
          (∀ v → Close d h x (pt v) → ∣ Fx - val v ∣ ≤ ε) →
          ∣ Fx - interp val x ∣ ≤ ε
  bound {x} {Fx} {ε} val x∈ u≤tN near =
    ∣∣≤-resp-≈ split
      (≤-trans (Σᵛ-∣∣≤ d K _)
      (≤-trans (Σᵛ-mono d K term)
               (≤-reflexive (trans (Σᵛ-*ˡ d K ε (λ v → hat v x))
                                   (trans (*-cong refl (Σᵛ-hat x∈ u≤tN)) (*-identityʳ ε))))))
    where
    φ : Vertex → A
    φ v = hat v x

    -- Σᵥ φ v · (F − val v) = F · Σᵥ φ v − interp = F − interp
    split : Σᵛ d K (λ v → φ v * (Fx - val v)) ≈ (Fx - interp val x)
    split =
      trans (Σᵛ-cong d K (λ v → solve 3 (λ p F w → p :* (F :- w) := F :* p :- p :* w)
                                         refl (φ v) Fx (val v)))
      (trans (Σᵛ-- d K (λ v → Fx * φ v) (λ v → φ v * val v))
      (trans (+-cong (trans (Σᵛ-*ˡ d K Fx φ) (trans (*-cong refl (Σᵛ-hat x∈ u≤tN)) (*-identityʳ Fx)))
                     refl)
             refl))

    -- Each term: φ v · ∣ F − val v ∣ ≤ ε · φ v, by "the cut is empty
    -- or x is near v", under ¬¬.
    term : ∀ v → ∣ φ v * (Fx - val v) ∣ ≤ (ε * φ v)
    term v = ∣∣≤-resp-≈′ (¬¬-≤ (≤⊎>-¬¬ c 0#) case)
      where
      c = cut d (T x) v 0# h
      Δ = Fx - val v

      ∣∣≤-resp-≈′ : (φ v * ∣ Δ ∣) ≤ (ε * φ v) → ∣ φ v * Δ ∣ ≤ (ε * φ v)
      ∣∣≤-resp-≈′ = ≤-respˡ-≈ (nonneg-*∣∣ (hat-nonneg v x) Δ)

      case : c ≤ 0# ⊎ 0# < c → (φ v * ∣ Δ ∣) ≤ (ε * φ v)
      case (inj₁ c≤0) = ≤-reflexive (trans (*-cong φ≈0 refl)
                                    (trans (zeroˡ ∣ Δ ∣) (sym (trans (*-cong refl φ≈0) (zeroʳ ε)))))
        where
        φ≈0 : φ v ≈ 0#
        φ≈0 = trans (*-cong refl (≤-antisym′ c≤0 (cut-nonneg d (T x) v 0# h))) (zeroʳ s)
      case (inj₂ 0<c) =
        ≤-respʳ-≈ (*-comm (φ v) ε)
          (*-mono-≤ˡ (hat-nonneg v x)
            (near v (λ i i<d → ∣x-t⊓u∣≤ (_∈[_,_].hi (x∈ i i<d)) (hat-near v x 0<c i i<d))))
