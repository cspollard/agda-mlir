{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Staged for agda-reals' Data.Real.Abstract.Derivative.Theorems
-- (UPSTREAM.md).  Same parameters as the target module.
--
-- Antiderivatives of uniformly continuous functions, over an Archimedean
-- Cauchy-complete ordered Heyting field with a pseudo-ordered lattice:
--
--   antiderivative  l < u and IsUniformlyContinuous l u f give a function G,
--              respecting ≈, with IsDerivative l u G f
--   ≤-lim      x ≤ y + 2/[1+ j ] for every large j gives x ≤ y
--
-- Construction (no division into cases on where x lies).  For N take the
-- step h = 1/[1+ N ], the cells tᵢ = l + i h for i < K (1 + N), where
-- u - l ≤ K, and the piecewise linear primitive of the step function
--     Gₙ x = Σᵢ f tᵢ · cl (x - tᵢ) ,   cl z = (z ⊔ 0) ⊓ h
-- (a ramp rising from 0 to h on [ tᵢ , tᵢ₊₁ ]; cl z = relu z - relu (z - h),
-- so the ramps telescope: Σᵢ cl (x - tᵢ) = x - l on [ l , u ]).
--
-- 1. Local estimate.  For a ≤ b in [ l , u ], p in [ a , b ], and h and b - a
--    both below half the modulus of f at ε,
--        ∣ Gₙ b - Gₙ a - f p (b - a) ∣ ≤ ε (b - a) .
--    The weights wᵢ = cl (b - tᵢ) - cl (a - tᵢ) are at least 0 and add up to
--    b - a; wᵢ vanishes unless a - h ≤ tᵢ ≤ b (a ¬¬ split: the goal is a ≤),
--    and there ∣ f tᵢ - f p ∣ ≤ ε.
-- 2. Cauchy.  The local estimate for two grids gives, for D = Gₙ - Gₘ,
--    ∣ D b - D a ∣ ≤ 2 ε (b - a) locally, hence globally (a local
--    Lipschitz bound is global, Upstream.Derivative.MeanValue.Local), and
--    D l = 0, so ∣ Gₙ x - Gₘ x ∣ ≤ 2 ε (x - l) ≤ 1/[1+ k ] once n, m are
--    large.  A regular sequence Gₛ₍ⱼ₎ x (S j increasing, S j ≥ j) has a limit
--    G x.  G is defined on all of A through x ↦ (x ⊔ l) ⊓ u.
-- 3. Derivative.  The local estimate for Gₛ₍ⱼ₎ plus ∣ G - Gₛ₍ⱼ₎ ∣ ≤ 1/[1+ j ] give
--    the estimate for G up to 2/[1+ j ] for every large j, and ≤-lim removes it.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Upstream.Derivative.Primitive
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Bundles using (module Equivalence)
open import Relation.Nullary.Negation using (¬_)
import Relation.Binary.PropositionalEquality.Core as ≡

open IsOrderedHeytingField F
open IsPseudoOrderedLattice L using (⊔-cong; ⊓-cong; x≤x⊔y; y≤x⊔y; x⊓y≤x; x⊓y≤y)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub; ⊓-glb)
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ; fromℕ-mono-≤; fromℕ-suc)
open import Data.Real.Abstract.Complete F
  using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+]; small-modulus; Within; mkWithin; Within-resp-≈;
         IsRegular; IsLimit; IsCauchyComplete; limit-unique)
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Derivative.Base F L using (IsDerivative; _∈[_,_]; mk∈)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Series.Base F L
  using (Σ[<_]_; Σ-cong; Σ-cong<; Σ-zero; Σ-+; Σ--; Σ-*ˡ; Σ-mono<; Σ-∣∣≤; Σ-telescope; abs)
open import Upstream.Lattice.Properties L using (x≤y⇒x⊔y≈y; y≤x⇒x⊔y≈x; y≤x⇒x⊓y≈y; x≤y⇒x⊓y≈x)
open import Upstream.Field.Properties F using (≤⇒-≤0)
open import Upstream.Field.Abs F L using (≈0⇒∣∣≤)
open import Upstream.Field.Lattice F L using (x-[x-y]⊔0; [x⊔0-c]⊔0)
open import Upstream.Field.Modulus F using (*1/[1+]-⊗≤)
open import Upstream.Order.Properties isPseudoOrder using (≤⊎>-¬¬; ¬¬-≤)
open import Upstream.Derivative.MeanValue F L using (module Local)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Small facts

private
  ≤-addʳ : ∀ {x b} → 0# ≤ b → x ≤ (x + b)
  ≤-addʳ {x} {b} 0≤b = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤b)

  abs-≈ : ∀ {h} → 0# ≤ h → ∣ h ∣ ≈ h
  abs-≈ {h} 0≤h = ≤-antisym (∣∣≤-nonneg 0≤h) (x≤∣x∣ h)

  -- ∣ a - b ∣ ≤ ε as the two inequalities of Within
  abs⇒Within : ∀ {ε a b} → ∣ a - b ∣ ≤ ε → Within ε a b
  abs⇒Within {ε} {a} {b} d = mkWithin (∣∣≤-lower d)
    (≤-respˡ-≈ (solve 2 (λ a b → :- (a :- b) := b :- a) refl a b) (∣∣≤-upper d))

  Within⇒abs : ∀ {ε a b} → Within ε a b → ∣ a - b ∣ ≤ ε
  Within⇒abs {ε} {a} {b} w = ∣∣≤-intro (Within.upper w)
    (≤-respˡ-≈ (solve 2 (λ a b → b :- a := :- (a :- b)) refl a b) (Within.lower w))

------------------------------------------------------------------------
-- Passing an estimate to a limit

≤-lim : IsArchimedean → ∀ {x y} (J : ℕ) →
        (∀ j → J ℕ.≤ j → x ≤ (y + (1/[1+ j ] + 1/[1+ j ]))) → x ≤ y
≤-lim arch {x} {y} J h y<x = h j (ℕP.m≤m+n J K) (≤-<-trans {y + (1/[1+ j ] + 1/[1+ j ])} {y + (1/[1+ K ] + 1/[1+ K ])} {x} step
                                                          (<-respʳ-≈ (solve 2 (λ x y → y :+ (x :- y) := x) refl x y) (+-mono-<ˡ y (proj₂ sm))))
  where
  sm = small-modulus arch (Equivalence.to x<y⇔0<y-x y<x)
  K = proj₁ sm
  j = J ℕ.+ K

  step : (y + (1/[1+ j ] + 1/[1+ j ])) ≤ (y + (1/[1+ K ] + 1/[1+ K ]))
  step = +-mono-≤ˡ y (+-mono-≤-≤ (1/[1+]-anti (ℕP.m≤n+m K J)) (1/[1+]-anti (ℕP.m≤n+m K J)))

------------------------------------------------------------------------
-- Clamping into [ 0 , h ]

module Clamp (h : A) (0≤h : 0# ≤ h) where

  cl : A → A
  cl z = (z ⊔ 0#) ⊓ h

  cl-cong : ∀ {z z′} → z ≈ z′ → cl z ≈ cl z′
  cl-cong e = ⊓-cong (⊔-cong e refl) refl

  cl-nonneg : ∀ z → 0# ≤ cl z
  cl-nonneg z = ⊓-glb (y≤x⊔y z 0#) 0≤h

  cl-mono : ∀ {z z′} → z ≤ z′ → cl z ≤ cl z′
  cl-mono {z} {z′} z≤z′ =
    ⊓-glb (≤-trans {cl z} {z ⊔ 0#} {z′ ⊔ 0#} (x⊓y≤x _ _) (⊔-lub (≤-trans {z} {z′} {z′ ⊔ 0#} z≤z′ (x≤x⊔y z′ 0#)) (y≤x⊔y z′ 0#)))
          (x⊓y≤y _ _)

  cl-≤0 : ∀ {z} → z ≤ 0# → cl z ≈ 0#
  cl-≤0 z≤0 = trans (⊓-cong (x≤y⇒x⊔y≈y z≤0) refl) (x≤y⇒x⊓y≈x 0≤h)

  cl-≥h : ∀ {z} → h ≤ z → cl z ≈ h
  cl-≥h h≤z = trans (⊓-cong (y≤x⇒x⊔y≈x (≤-trans 0≤h h≤z)) refl) (y≤x⇒x⊓y≈y h≤z)

  -- cl z = relu z - relu (z - h)
  cl-tel : ∀ z → cl z ≈ ((z ⊔ 0#) - ((z - h) ⊔ 0#))
  cl-tel z = trans (sym (x-[x-y]⊔0 (z ⊔ 0#) h)) (+-cong refl (-‿cong ([x⊔0-c]⊔0 0≤h z)))

  -- the ramps at the grid points s - i h add up to s on [ 0 , C h ]
  part : ∀ C s → 0# ≤ s → s ≤ (fromℕ C * h) →
         (Σ[< C ] λ i → cl (s - (fromℕ i * h))) ≈ s
  part C s 0≤s s≤Ch =
    trans (Σ-cong C term)
    (trans (Σ-telescope T C)
           (trans (+-cong TC (-‿cong T0)) (solve 1 (λ s → con (+ 0) :+ :- (:- s) := s) refl s)))
    where
    T : ℕ → A
    T i = - ((s - (fromℕ i * h)) ⊔ 0#)

    term : ∀ i → cl (s - (fromℕ i * h)) ≈ (T (suc i) - T i)
    term i = trans (cl-tel (s - (fromℕ i * h)))
             (trans (+-cong refl (-‿cong (⊔-cong (solve 3 (λ s i h → (s :- i :* h) :- h := s :- (con (+ 1) :+ i) :* h) refl s (fromℕ i) h) refl)))
                    (solve 2 (λ x y → x :- y := (:- y) :- (:- x)) refl _ _))

    TC : T C ≈ 0#
    TC = trans (-‿cong (x≤y⇒x⊔y≈y (≤⇒-≤0 s≤Ch))) -0≈0

    T0 : T 0 ≈ (- s)
    T0 = -‿cong (trans (⊔-cong (solve 2 (λ s h → s :- con (+ 0) :* h := s) refl s h) refl) (y≤x⇒x⊔y≈x 0≤s))

------------------------------------------------------------------------
-- Riemann sums with ramps

module Riem (f : A → A) (l h : A) (0≤h : 0# ≤ h) where

  open Clamp h 0≤h public

  pt : ℕ → A
  pt i = l + (fromℕ i * h)

  cell : A → ℕ → A
  cell x i = cl (x - pt i)

  Fn : ℕ → A → A
  Fn C x = Σ[< C ] λ i → f (pt i) * cell x i

  l≤pt : ∀ i → l ≤ pt i
  l≤pt i = ≤-addʳ (0≤*0≤ (0≤fromℕ i) 0≤h)

  Fn-cong : ∀ C {x y} → x ≈ y → Fn C x ≈ Fn C y
  Fn-cong C e = Σ-cong C (λ i → *-cong refl (cl-cong (+-cong e refl)))

  part′ : ∀ C x → l ≤ x → (x - l) ≤ (fromℕ C * h) → (Σ[< C ] cell x) ≈ (x - l)
  part′ C x l≤x x-l≤ =
    trans (Σ-cong C (λ i → cl-cong (solve 4 (λ x l i h → x :- (l :+ i :* h) := (x :- l) :- i :* h) refl x l (fromℕ i) h)))
          (part C (x - l) (≤⇒0≤- l≤x) x-l≤)

  cell-≤0 : ∀ {x} i → x ≤ pt i → cell x i ≈ 0#
  cell-≤0 i x≤ = cl-≤0 (≤⇒-≤0 x≤)

  cell-≥h : ∀ {x} i → (pt i + h) ≤ x → cell x i ≈ h
  cell-≥h {x} i p≤x =
    cl-≥h (0≤-⇒≤ {h} {x - pt i}
             (≤-respʳ-≈ (solve 3 (λ x p h → x :- (p :+ h) := (x :- p) :- h) refl x (pt i) h) (≤⇒0≤- p≤x)))

  -- the weight of cell i in the increment from a to b
  wt : A → A → ℕ → A
  wt a b i = cell b i - cell a i

  wt-nonneg : ∀ {a b} → a ≤ b → ∀ i → 0# ≤ wt a b i
  wt-nonneg {a} {b} a≤b i = ≤⇒0≤- (cl-mono (+-mono-≤ (- pt i) a≤b))

  -- both ends on one side of the cell
  wt-≈0 : ∀ {a b} i → (b ≤ pt i) ⊎ ((pt i + h) ≤ a) → a ≤ b → wt a b i ≈ 0#
  wt-≈0 {a} {b} i (inj₁ b≤) a≤b =
    trans (+-cong (cell-≤0 i b≤) (-‿cong (cell-≤0 i (≤-trans {a} {b} {pt i} a≤b b≤)))) (solve 0 (con (+ 0) :+ :- (con (+ 0)) := con (+ 0)) refl)
  wt-≈0 {a} {b} i (inj₂ ≤a) a≤b =
    trans (+-cong (cell-≥h i (≤-trans {pt i + h} {a} {b} ≤a a≤b)) (-‿cong (cell-≥h i ≤a))) (-‿inverseʳ h)

  module Est (u ε θ : A) (0≤ε : 0# ≤ ε)
             (H : ∀ s t → s ∈[ l , u ] → t ∈[ l , u ] → ∣ s - t ∣ ≤ θ → ∣ f s - f t ∣ ≤ ε)
             (a b p : A) (l≤a : l ≤ a) (a≤p : a ≤ p) (p≤b : p ≤ b) (b≤u : b ≤ u)
             (small : (h + (b - a)) ≤ θ) where

    a≤b : a ≤ b
    a≤b = ≤-trans {a} {p} {b} a≤p p≤b

    w : ℕ → A
    w = wt a b

    -- a vanishing weight
    cell-0 : ∀ i → w i ≈ 0# → ∣ (f (pt i) - f p) * w i ∣ ≤ (ε * w i)
    cell-0 i w0 = ≈0⇒∣∣≤ (trans (*-cong refl w0) (zeroʳ _))
                         (0≤*0≤ 0≤ε (wt-nonneg a≤b i))

    -- a cell that meets [ a - h , b ]: its point is within θ of p
    cell-near : ∀ i → pt i ≤ b → a ≤ (pt i + h) → ∣ (f (pt i) - f p) * w i ∣ ≤ (ε * w i)
    cell-near i pi≤b a≤pi+h = ∣*∣≤ {a = ε} {b = w i} fb (∣∣≤-nonneg (wt-nonneg a≤b i))
      where
      pi∈ : pt i ∈[ l , u ]
      pi∈ = mk∈ (l≤pt i) (≤-trans {pt i} {b} {u} pi≤b b≤u)

      p∈ : p ∈[ l , u ]
      p∈ = mk∈ (≤-trans {l} {a} {p} l≤a a≤p) (≤-trans {p} {b} {u} p≤b b≤u)

      up : (pt i - p) ≤ θ
      up = ≤-trans {pt i - p} {h + (b - a)} {θ}
             (≤-trans {pt i - p} {b - a} {h + (b - a)} (+-mono-≤-≤ pi≤b (-‿anti-≤ a≤p))
                (≤-respʳ-≈ (+-comm (b - a) h) (≤-addʳ {x = b - a} 0≤h)))
             small

      a-h≤pi : (a - h) ≤ pt i
      a-h≤pi = 0≤-⇒≤ {a - h} {pt i}
                 (≤-respʳ-≈ (solve 3 (λ a p h → (p :+ h) :- a := p :- (a :- h)) refl a (pt i) h) (≤⇒0≤- a≤pi+h))

      dn : (- (pt i - p)) ≤ θ
      dn = ≤-trans { - (pt i - p)} {h + (b - a)} {θ}
             (≤-respˡ-≈ (solve 2 (λ p x → p :- x := :- (x :- p)) refl p (pt i))
                (≤-respʳ-≈ (solve 3 (λ h b a → b :- (a :- h) := h :+ (b :- a)) refl h b a)
                   (+-mono-≤-≤ p≤b (-‿anti-≤ a-h≤pi))))
             small

      fb : ∣ f (pt i) - f p ∣ ≤ ε
      fb = H (pt i) p pi∈ p∈ (∣∣≤-intro up dn)

    cell-bd : ∀ i → ∣ (f (pt i) - f p) * w i ∣ ≤ (ε * w i)
    cell-bd i = ¬¬-≤ (≤⊎>-¬¬ (pt i) b) split₁
      where
      split₁ : (pt i ≤ b ⊎ b < pt i) → ∣ (f (pt i) - f p) * w i ∣ ≤ (ε * w i)
      split₁ (inj₂ b<pi) = cell-0 i (wt-≈0 i (inj₁ (<⇒≤ b<pi)) a≤b)
      split₁ (inj₁ pi≤b) = ¬¬-≤ (≤⊎>-¬¬ a (pt i + h)) split₂
        where
        split₂ : (a ≤ (pt i + h) ⊎ (pt i + h) < a) → ∣ (f (pt i) - f p) * w i ∣ ≤ (ε * w i)
        split₂ (inj₁ a≤) = cell-near i pi≤b a≤
        split₂ (inj₂ lt) = cell-0 i (wt-≈0 i (inj₂ (<⇒≤ lt)) a≤b)

    -- the estimate for the Riemann sum with C cells, if they cover [ l , b ]
    est-sum : ∀ C → (b - l) ≤ (fromℕ C * h) →
              ∣ (Fn C b - Fn C a) - (f p * (b - a)) ∣ ≤ (ε * (b - a))
    est-sum C b-l≤ =
      ≤-trans {∣ (Fn C b - Fn C a) - (f p * (b - a)) ∣} {Σ[< C ] (λ i → ε * w i)} {ε * (b - a)}
        (≤-trans {∣ (Fn C b - Fn C a) - (f p * (b - a)) ∣} {Σ[< C ] (abs T)} {Σ[< C ] (λ i → ε * w i)}
           (∣∣≤-resp-≈ eq (Σ-∣∣≤ T C)) (Σ-mono< C (λ i _ → cell-bd i)))
        (≤-reflexive (trans (Σ-*ˡ ε w C) (*-cong refl Σw)))
      where
      T : ℕ → A
      T i = (f (pt i) - f p) * w i

      a-l≤ : (a - l) ≤ (fromℕ C * h)
      a-l≤ = ≤-trans {a - l} {b - l} {fromℕ C * h} (+-mono-≤-≤ a≤b ≤-refl) b-l≤

      Σw : (Σ[< C ] w) ≈ (b - a)
      Σw = trans (Σ-- (cell b) (cell a) C)
                 (trans (+-cong (part′ C b (≤-trans {l} {a} {b} l≤a a≤b) b-l≤) (-‿cong (part′ C a l≤a a-l≤)))
                        (solve 3 (λ a b l → (b :- l) :- (a :- l) := b :- a) refl a b l))

      eq : (Σ[< C ] T) ≈ ((Fn C b - Fn C a) - (f p * (b - a)))
      eq = trans (Σ-cong C (λ i → solve 4 (λ fi fp cb ca → (fi :- fp) :* (cb :- ca) := (fi :* cb :- fi :* ca) :- fp :* (cb :- ca))
                                          refl (f (pt i)) (f p) (cell b i) (cell a i)))
           (trans (Σ-- (λ i → f (pt i) * cell b i - f (pt i) * cell a i) (λ i → f p * w i) C)
                  (+-cong (Σ-- (λ i → f (pt i) * cell b i) (λ i → f (pt i) * cell a i) C)
                          (-‿cong (trans (Σ-*ˡ (f p) w C) (*-cong refl Σw)))))

------------------------------------------------------------------------
-- The primitive

module Main (arch : IsArchimedean) (CC : IsCauchyComplete) {l u : A} {f : A → A} (l<u : l < u)
            (UC : IsUniformlyContinuous l u f) where

  open IsUniformlyContinuous UC renaming (ω to ωf; est to estf)

  l≤u : l ≤ u
  l≤u = <⇒≤ l<u

  l∈ : l ∈[ l , u ]
  l∈ = mk∈ ≤-refl l≤u

  Kb : Σ[ K ∈ ℕ ] ((u - l) ≤ fromℕ K)
  Kb = bound-ℕ arch (u - l)

  K : ℕ
  K = proj₁ Kb

  module R (N : ℕ) = Riem f l (1/[1+ N ]) (0≤1/[1+] N)

  cells : ℕ → ℕ
  cells N = K ℕ.* suc N

  FN : ℕ → A → A
  FN N = R.Fn N (cells N)

  FN-cong : ∀ N {x y} → x ≈ y → FN N x ≈ FN N y
  FN-cong N = R.Fn-cong N (cells N)

  -- the cells cover [ l , u ]
  cover : ∀ N → (u - l) ≤ (fromℕ (cells N) * 1/[1+ N ])
  cover N = ≤-trans {u - l} {fromℕ K} {fromℕ (cells N) * 1/[1+ N ]} (proj₂ Kb) (≤-reflexive (sym eq))
    where
    eq : (fromℕ (K ℕ.* suc N) * 1/[1+ N ]) ≈ fromℕ K
    eq = trans (*-cong (fromℕ-* K (suc N)) refl)
         (trans (*-assoc (fromℕ K) (fromℕ (suc N)) 1/[1+ N ])
                (trans (*-cong refl (1/[1+]-inverse N)) (*-identityʳ _)))

  FN-l : ∀ N → FN N l ≈ 0#
  FN-l N = trans (Σ-cong< (cells N) (λ i _ → trans (*-cong refl (R.cell-≤0 N {l} i (R.l≤pt N i))) (zeroʳ _)))
                 (Σ-zero (cells N))

  close⇒ : ∀ {x y ε} → ∣ x - y ∣ ≤ ε → (y - x) ≤ ε
  close⇒ {x} {y} d = ≤-respˡ-≈ (solve 2 (λ x y → :- (x :- y) := y :- x) refl x y) (∣∣≤-upper d)

  -- 1. the local estimate
  local : ∀ n N → (ωf n ⊗ 1) ℕ.≤ N → ∀ a b p → l ≤ a → a ≤ p → p ≤ b → b ≤ u →
          (b - a) ≤ 1/[1+ ωf n ⊗ 1 ] →
          ∣ (FN N b - FN N a) - (f p * (b - a)) ∣ ≤ (1/[1+ n ] * (b - a))
  local n N m≤N a b p l≤a a≤p p≤b b≤u close =
    R.Est.est-sum N u 1/[1+ n ] 1/[1+ ωf n ] (0≤1/[1+] n) (λ s t s∈ t∈ c → estf n s t s∈ t∈ c)
                  a b p l≤a a≤p p≤b b≤u small (cells N)
                  (≤-trans {b - l} {u - l} {fromℕ (cells N) * 1/[1+ N ]} (+-mono-≤ (- l) b≤u) (cover N))
    where
    small : (1/[1+ N ] + (b - a)) ≤ 1/[1+ ωf n ]
    small = ≤-respʳ-≈ (1/[1+]-half (ωf n)) (+-mono-≤-≤ (1/[1+]-anti m≤N) close)

  -- 2. Cauchy
  ν : ℕ → ℕ
  ν n = ωf ((n ⊗ 1) ⊗ K) ⊗ 1

  cauchy : ∀ n N N′ → ν n ℕ.≤ N → ν n ℕ.≤ N′ → ∀ x → x ∈[ l , u ] →
           ∣ FN N x - FN N′ x ∣ ≤ 1/[1+ n ]
  cauchy n N N′ ≤N ≤N′ x x∈ =
    ≤-trans {∣ FN N x - FN N′ x ∣} {c * (x - l)} {1/[1+ n ]}
      (∣∣≤-resp-≈ (trans (+-cong refl (-‿cong Dl≈0)) (solve 1 (λ d → d :- con (+ 0) := d) refl _))
                  (G l x l∈ x∈ (_∈[_,_].lo x∈)))
      (≤-trans {c * (x - l)} {1/[1+ n ⊗ 1 ] + 1/[1+ n ⊗ 1 ]} {1/[1+ n ]}
         (≤-respˡ-≈ (solve 2 (λ e d → d :* e :+ d :* e := (e :+ e) :* d) refl ε₁ (x - l))
                    (+-mono-≤-≤ half half))
         (≤-reflexive (1/[1+]-half n)))
    where
    ε₁ : A
    ε₁ = 1/[1+ (n ⊗ 1) ⊗ K ]

    c : A
    c = ε₁ + ε₁

    D : A → A
    D y = FN N y - FN N′ y

    Dl≈0 : D l ≈ 0#
    Dl≈0 = trans (+-cong (FN-l N) (-‿cong (FN-l N′))) (solve 0 (con (+ 0) :- con (+ 0) := con (+ 0)) refl)

    half : ((x - l) * ε₁) ≤ 1/[1+ n ⊗ 1 ]
    half = *1/[1+]-⊗≤ {c = x - l} K (n ⊗ 1) (≤-trans {x - l} {u - l} {fromℕ K} (+-mono-≤ (- l) (_∈[_,_].hi x∈)) (proj₂ Kb))

    loc : ∀ s t → s ∈[ l , u ] → t ∈[ l , u ] → s ≤ t → ∣ s - t ∣ ≤ 1/[1+ ν n ] → ∣ D t - D s ∣ ≤ (c * (t - s))
    loc s t s∈ t∈ s≤t cl =
      ∣∣≤-resp-≈ (solve 7 (λ Nt Ns Mt Ms fs t s → ((Nt :- Ns) :- fs :* (t :- s)) :- ((Mt :- Ms) :- fs :* (t :- s)) := (Nt :- Mt) :- (Ns :- Ms))
                          refl (FN N t) (FN N s) (FN N′ t) (FN N′ s) (f s) t s)
                 (≤-respʳ-≈ (solve 2 (λ e d → e :* d :+ e :* d := (e :+ e) :* d) refl ε₁ (t - s))
                    (∣-∣≤ (local ((n ⊗ 1) ⊗ K) N ≤N s t s (_∈[_,_].lo s∈) ≤-refl s≤t (_∈[_,_].hi t∈) (close⇒ cl))
                          (local ((n ⊗ 1) ⊗ K) N′ ≤N′ s t s (_∈[_,_].lo s∈) ≤-refl s≤t (_∈[_,_].hi t∈) (close⇒ cl))))

    G : ∀ s t → s ∈[ l , u ] → t ∈[ l , u ] → s ≤ t → ∣ D t - D s ∣ ≤ (c * (t - s))
    G = Local.global arch D c (ν n) loc

  -- the sequence of grids
  S : ℕ → ℕ
  S zero    = ν 0
  S (suc j) = suc (S j ℕ.+ ν (suc j))

  S-≥ : ∀ j → j ℕ.≤ S j
  S-≥ zero    = ℕ.z≤n
  S-≥ (suc j) = ℕ.s≤s (ℕP.≤-trans (S-≥ j) (ℕP.m≤m+n (S j) (ν (suc j))))

  S-ν : ∀ j i → i ℕ.≤ j → ν i ℕ.≤ S j
  S-ν zero    zero    _   = ℕP.≤-refl
  S-ν (suc j) i       i≤ = [ (λ i<sj → ℕP.≤-trans (S-ν j i (ℕP.≤-pred i<sj)) (ℕP.≤-trans (ℕP.m≤m+n (S j) (ν (suc j))) (ℕP.n≤1+n _)))
                           , (λ i≡ → ≡.subst (λ k → ν k ℕ.≤ S (suc j)) (≡.sym i≡) (ℕP.≤-trans (ℕP.m≤n+m (ν (suc j)) (S j)) (ℕP.n≤1+n _))) ]′
                           (ℕP.m≤n⇒m<n∨m≡n i≤)

  seq : A → ℕ → A
  seq x n = FN (S n) x

  reg : ∀ x → x ∈[ l , u ] → IsRegular (seq x)
  reg x x∈ m n = [ left , right ]′ (ℕP.≤-total m n)
    where
    key : ∀ i j → i ℕ.≤ j → ∣ seq x i - seq x j ∣ ≤ 1/[1+ i ]
    key i j i≤j = cauchy i (S i) (S j) (S-ν i i ℕP.≤-refl) (S-ν j i i≤j) x x∈

    left : m ℕ.≤ n → Within (1/[1+ m ] + 1/[1+ n ]) (seq x m) (seq x n)
    left m≤n = abs⇒Within (≤-trans {∣ seq x m - seq x n ∣} {1/[1+ m ]} {1/[1+ m ] + 1/[1+ n ]}
                                   (key m n m≤n) (≤-addʳ (0≤1/[1+] n)))

    right : n ℕ.≤ m → Within (1/[1+ m ] + 1/[1+ n ]) (seq x m) (seq x n)
    right n≤m = abs⇒Within (≤-trans {∣ seq x m - seq x n ∣} {1/[1+ n ]} {1/[1+ m ] + 1/[1+ n ]}
                                    (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (seq x n) (seq x m)) (key n m n≤m))
                                    (≤-respʳ-≈ (+-comm (1/[1+ n ]) (1/[1+ m ])) (≤-addʳ (0≤1/[1+] m))))

  -- G is defined on all of A by clamping into [ l , u ]
  xc : A → A
  xc x = (x ⊔ l) ⊓ u

  xc∈ : ∀ x → xc x ∈[ l , u ]
  xc∈ x = mk∈ (⊓-glb (y≤x⊔y x l) l≤u) (x⊓y≤y _ _)

  xc≈ : ∀ {x} → x ∈[ l , u ] → xc x ≈ x
  xc≈ x∈ = trans (⊓-cong (y≤x⇒x⊔y≈x (_∈[_,_].lo x∈)) refl) (x≤y⇒x⊓y≈x (_∈[_,_].hi x∈))

  xc-cong : ∀ {x y} → x ≈ y → xc x ≈ xc y
  xc-cong e = ⊓-cong (⊔-cong e refl) refl

  lim : ∀ x → Σ[ v ∈ A ] IsLimit (seq (xc x)) v
  lim x = IsCauchyComplete.limit CC (seq (xc x)) (reg (xc x) (xc∈ x))

  G : A → A
  G x = proj₁ (lim x)

  G-lim : ∀ x → x ∈[ l , u ] → IsLimit (seq x) (G x)
  G-lim x x∈ n = Within-resp-≈ refl (FN-cong (S n) (xc≈ x∈)) refl (proj₂ (lim x) n)

  G-cong : ∀ {x y} → x ≈ y → G x ≈ G y
  G-cong {x} {y} e = limit-unique arch {seq (xc x)} (proj₂ (lim x))
    (λ n → Within-resp-≈ refl (FN-cong (S n) (xc-cong (sym e))) refl (proj₂ (lim y) n))

  -- 3. the derivative
  est-ord : ∀ n a b p → l ≤ a → a ≤ p → p ≤ b → b ≤ u → (b - a) ≤ 1/[1+ ωf n ⊗ 1 ] →
            ∣ (G b - G a) - (f p * (b - a)) ∣ ≤ (1/[1+ n ] * (b - a))
  est-ord n a b p l≤a a≤p p≤b b≤u close = ≤-lim arch (ωf n ⊗ 1) bound
    where
    a∈ : a ∈[ l , u ]
    a∈ = mk∈ l≤a (≤-trans {a} {b} {u} (≤-trans {a} {p} {b} a≤p p≤b) b≤u)

    b∈ : b ∈[ l , u ]
    b∈ = mk∈ (≤-trans {l} {a} {b} l≤a (≤-trans {a} {p} {b} a≤p p≤b)) b≤u

    bound : ∀ j → (ωf n ⊗ 1) ℕ.≤ j →
            ∣ (G b - G a) - (f p * (b - a)) ∣ ≤ ((1/[1+ n ] * (b - a)) + (1/[1+ j ] + 1/[1+ j ]))
    bound j J≤j =
      ∣∣≤-resp-≈ (solve 6 (λ Nb Na Gb Ga fp d → ((Nb :- Na) :- fp :* d) :- ((Nb :- Gb) :- (Na :- Ga)) := (Gb :- Ga) :- fp :* d)
                    refl (FN (S j) b) (FN (S j) a) (G b) (G a) (f p) (b - a))
        (∣-∣≤ (local n (S j) (ℕP.≤-trans J≤j (S-≥ j)) a b p l≤a a≤p p≤b b≤u close)
              (∣-∣≤ (Within⇒abs (G-lim b b∈ j)) (Within⇒abs (G-lim a a∈ j))))

  deriv : IsDerivative l u G f
  deriv = record { ω = λ n → ωf n ⊗ 1 ; est = est }
    where
    est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ ωf n ⊗ 1 ] →
          ∣ (G y - G x) - (f x * (y - x)) ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)
    est n x y x∈ y∈ close = ¬¬-≤ (≤⊎>-¬¬ x y) split
      where
      split : (x ≤ y ⊎ y < x) → ∣ (G y - G x) - (f x * (y - x)) ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)
      split (inj₁ x≤y) =
        ≤-respʳ-≈ (*-cong refl (sym (abs-≈ (≤⇒0≤- x≤y))))
          (est-ord n x y x (_∈[_,_].lo x∈) ≤-refl x≤y (_∈[_,_].hi y∈) (close⇒ close))
      split (inj₂ y<x) =
        ≤-respʳ-≈ (*-cong refl (trans (sym (abs-≈ (≤⇒0≤- (<⇒≤ y<x)))) (∣x-y∣≈∣y-x∣ x y)))
          (∣∣≤-resp-≈ (solve 5 (λ Gx Gy fx x y → :- ((Gx :- Gy) :- fx :* (x :- y)) := (Gy :- Gx) :- fx :* (y :- x)) refl (G x) (G y) (f x) x y)
            (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ _))
               (est-ord n y x x (_∈[_,_].lo y∈) (<⇒≤ y<x) ≤-refl (_∈[_,_].hi x∈) (∣∣≤-lower close))))


antiderivative : IsArchimedean → IsCauchyComplete → ∀ {l u f} → l < u → IsUniformlyContinuous l u f →
           Σ[ G ∈ (A → A) ] (IsDerivative l u G f × (∀ {x y} → x ≈ y → G x ≈ G y))
antiderivative arch CC l<u UC = Main.G arch CC l<u UC , Main.deriv arch CC l<u UC , Main.G-cong arch CC l<u UC
