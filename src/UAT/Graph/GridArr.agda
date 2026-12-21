{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A grid net for an array of coordinates (UAT.md, phase 8).
--
-- Coordinate i < C lies in [ lo i , hi i ] (lo i ≤ hi i), and an array
-- is f r i for rows r < R.  With ε = 1/[1+ k ] the grid points of
-- coordinate i are
--     ref i m = (lo i + m · ε) ⊓ hi i        (m a natural number),
-- all in the box.  Module Arr proves
--
--   arr   every array f in the box is, in a double negation, within ε
--         (in every entry) of the grid array whose entry (r, i) is
--         ref i (dig K a (r * C + i)) for some a < suc K ^ (R * C)
--
-- (a is the base-suc K number whose digits choose the grid points; K is
-- a natural number from the widths of the box).  The one-coordinate
-- step is cell-close; the choice of a cell for every entry is
-- UAT.PL.Histogram's cells.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Graph.GridArr
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Negation using (¬_)

open IsOrderedHeytingField F hiding (zero)
open IsPseudoOrderedLattice L using (x⊓y≤y)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+]; fromℕ-*; fromℕ≤suc; bound-ℕ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤ˡ; *-mono-≤-nonneg; x-y+y≈x)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ≤⇒0≤-; 0≤*0≤)
open import Upstream.Field.Properties F using (x≤x+y)
open import Upstream.Field.Abs F L using (∣x-t⊓u∣≤; ∣x-y∣≤⇐)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import UAT.Base F L using (Point)
open import UAT.PL.Histogram F L using (Cell; cells)
open import UAT.Graph.Digits using (dmz; dmz-at; dmz-lt; idx-<; dig; enc; dig-enc; enc-lt)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- One coordinate: a cell of width ε = 1/[1+ k ]

cell-close : ∀ {lo hi z m K} k → lo ≤ z → z ≤ hi →
             Cell K ((z - lo) * fromℕ (suc k)) m →
             ∣ z - ((lo + (fromℕ m * 1/[1+ k ])) ⊓ hi) ∣ ≤ 1/[1+ k ]
cell-close {lo} {hi} {z} {m} k lo≤z z≤hi (_ , lowc , upc) =
  ∣x-t⊓u∣≤ z≤hi (∣x-y∣≤⇐ {z} {t} {ε} B2 (≤-trans B1 (x≤x+y 0≤ε)))
  where
  ε = 1/[1+ k ]
  s = fromℕ (suc k)
  t = lo + (fromℕ m * ε)
  0≤ε = 0≤1/[1+] k

  sε : (((z - lo) * s) * ε) ≈ (z - lo)
  sε = trans (*-assoc (z - lo) s ε) (trans (*-cong refl (trans (*-comm s ε) (trans (*-comm ε s) (1/[1+]-inverse k)))) (*-identityʳ (z - lo)))

  A1 : (fromℕ m * ε) ≤ (z - lo)
  A1 = ≤-respʳ-≈ sε (*-mono-≤-nonneg 0≤ε lowc)

  A2 : (z - lo) ≤ (ε + (fromℕ m * ε))
  A2 = ≤-respˡ-≈ sε
         (≤-respʳ-≈ (solve 2 (λ M ε → (con (+ 1) :+ M) :* ε := ε :+ M :* ε) refl (fromℕ m) ε)
                    (*-mono-≤-nonneg 0≤ε upc))

  B1 : t ≤ z
  B1 = ≤-respʳ-≈ (solve 2 (λ lo z → lo :+ (z :- lo) := z) refl lo z) (+-mono-≤ˡ lo A1)

  B2 : z ≤ (t + ε)
  B2 = ≤-respˡ-≈ (x-y+y≈x z lo)
         (≤-respʳ-≈ (solve 3 (λ ε M lo → (ε :+ M :* ε) :+ lo := (lo :+ M :* ε) :+ ε) refl ε (fromℕ m) lo)
                    (+-mono-≤ lo A2))

------------------------------------------------------------------------
-- A natural number bounding the widths of finitely many coordinates

widths : IsArchimedean → ∀ C (lo hi : Point) → Σ[ W ∈ ℕ ] (∀ i → i ℕ.< C → (hi i - lo i) ≤ fromℕ W)
widths arch zero    lo hi = 0 , λ i ()
widths arch (suc C) lo hi =
  (W₀ ℕ.+ W′) , go
  where
  b₀ = bound-ℕ arch (hi 0 - lo 0)
  W₀ = proj₁ b₀
  r  = widths arch C (λ i → lo (suc i)) (λ i → hi (suc i))
  W′ = proj₁ r
  go : ∀ i → i ℕ.< suc C → (hi i - lo i) ≤ fromℕ (W₀ ℕ.+ W′)
  go zero    _          = ≤-trans (proj₂ b₀) (fromℕ-mono-≤ (ℕP.m≤m+n W₀ W′))
  go (suc i) (ℕ.s≤s i<C) = ≤-trans (proj₂ r i i<C) (fromℕ-mono-≤ (ℕP.m≤n+m W′ W₀))

------------------------------------------------------------------------
-- The grid net of an array

module Arr (arch : IsArchimedean) (C k : ℕ) (lo hi : Point)
           (lohi : ∀ i → i ℕ.< C → lo i ≤ hi i) where

  ε = 1/[1+ k ]
  s = fromℕ (suc k)

  wb = widths arch C lo hi
  W  = proj₁ wb

  -- the digits are in base suc Kc
  Kc : ℕ
  Kc = W ℕ.* suc k

  ref : ℕ → ℕ → A
  ref i m = (lo i + (fromℕ m * ε)) ⊓ hi i

  ref∈ : ∀ i m → i ℕ.< C → ref i m ∈[ lo i , hi i ]
  ref∈ i m i<C =
    mk∈ (⊓-glb (x≤x+y (0≤*0≤ (0≤fromℕ m) (0≤1/[1+] k))) (lohi i i<C)) (x⊓y≤y _ _)

  arr : ∀ R (f : ℕ → ℕ → A) → (∀ r i → r ℕ.< R → i ℕ.< C → f r i ∈[ lo i , hi i ]) →
        ¬ ¬ (Σ[ a ∈ ℕ ] (a ℕ.< suc Kc ^ (R ℕ.* C) ×
             (∀ r i → r ℕ.< R → i ℕ.< C → ∣ f r i - ref i (dig Kc a (r ℕ.* C ℕ.+ i)) ∣ ≤ ε)))
  arr R f f∈ ¬c = cells Kc (R ℕ.* C) v bnd (λ { (m , cm) →
      ¬c (enc Kc m (R ℕ.* C) , enc-lt Kc (R ℕ.* C) m (λ j j<RC → ℕ.s≤s (proj₁ (cm j j<RC))) ,
          fin m cm) })
    where
    vAt : ℕ × ℕ → A
    vAt p = (f (proj₁ p) (proj₂ p) - lo (proj₂ p)) * s

    v : ℕ → A
    v j = vAt (dmz C j)

    bound1 : ∀ r i → r ℕ.< R → i ℕ.< C → vAt (r , i) ≤ fromℕ (suc Kc)
    bound1 r i r<R i<C =
      ≤-trans
        (*-mono-≤-nonneg (0≤fromℕ (suc k))
          (≤-trans (+-mono-≤ (- lo i) (_∈[_,_].hi (f∈ r i r<R i<C))) (proj₂ wb i i<C)))
        (≤-trans (≤-respʳ-≈ (sym (fromℕ-* W (suc k))) ≤-refl) (fromℕ≤suc Kc))

    bnd : ∀ j → j ℕ.< R ℕ.* C → (0# ≤ v j) × (v j ≤ fromℕ (suc Kc))
    bnd j j<RC =
      0≤*0≤ (≤⇒0≤- (_∈[_,_].lo (f∈ _ _ (proj₁ q) (proj₂ q)))) (0≤fromℕ (suc k)) ,
      bound1 _ _ (proj₁ q) (proj₂ q)
      where q = dmz-lt C R j j<RC

    fin : ∀ m → (∀ j → j ℕ.< R ℕ.* C → Cell Kc (v j) (m j)) →
          ∀ r i → r ℕ.< R → i ℕ.< C → ∣ f r i - ref i (dig Kc (enc Kc m (R ℕ.* C)) (r ℕ.* C ℕ.+ i)) ∣ ≤ ε
    fin m cm r i r<R i<C =
      ≡.subst (λ x → ∣ f r i - ref i x ∣ ≤ ε) (≡.sym dg) (cell-close k (_∈[_,_].lo fi) (_∈[_,_].hi fi) cell′)
      where
      fi = f∈ r i r<R i<C
      j<RC = idx-< r R C i r<R i<C
      cell′ : Cell Kc ((f r i - lo i) * s) (m (r ℕ.* C ℕ.+ i))
      cell′ = ≡.subst (λ p → Cell Kc (vAt p) (m (r ℕ.* C ℕ.+ i))) (dmz-at C r i i<C) (cm _ j<RC)
      dg : dig Kc (enc Kc m (R ℕ.* C)) (r ℕ.* C ℕ.+ i) ≡ m (r ℕ.* C ℕ.+ i)
      dg = dig-enc Kc (R ℕ.* C) m _ j<RC (λ j j<RC′ → ℕ.s≤s (proj₁ (cm j j<RC′)))
