{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Distances to reference graphs: the costs (UAT.md, phase 8).
--
-- A layout names the coordinates of a state vector by pairs (a, u):
-- node u of reference graph a (a < N, u < n), coordinate idx a u < dim.
-- For reference graphs (Ea a, xa a) the cost of matching slot w of the
-- reference node (a, u) with a message y = (edge feature, state):
--
--   cost¹ a u w y    ∥ Ea a u w − edge part of y ∥∞ ⊔ ∥ xa a w − node part of y ∥∞
--                    (first round: the states are node features)
--   cost² a u w y    ∥ Ea a u w − edge part of y ∥∞ ⊔ (state part of y)(idx a w)
--                    (later rounds: the state is a vector of distances)
--
-- both 1-Lipschitz in y (cost¹-lip, cost²-lip) and nonnegative.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Graph.Ref
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; proj₁; proj₂; _×_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F hiding (zero)
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; ∣x-y∣≈∣y-x∣; ∣∣≤-nonneg; ∣∣≤-lower; ∣∣≤-intro)
open import Upstream.Field.Abs F L using (∣-∣-tri; ≤-shift; ≤-shift⁻¹; ∣x-y∣≤⇐)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; x-y+y≈x; +-reflects-≤)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

open import UAT.Base F L using (Point; Close; Tuple)
open import UAT.Graph.Base F L using (Edges; cat)
open import UAT.Graph.Match F L using (maxᵗ; maxᵗ-≥; 0≤maxᵗ; maxᵗ-lub; maxᵗ-lip)

------------------------------------------------------------------------
-- Layouts

record Layout (n : ℕ) : Set where
  field
    N       : ℕ
    dim     : ℕ
    idx     : ℕ → ℕ → ℕ
    dec     : ℕ → ℕ × ℕ
    dec-idx : ∀ a u → u ℕ.< n → dec (idx a u) ≡ (a , u)
    idx-lt  : ∀ a u → a ℕ.< N → u ℕ.< n → idx a u ℕ.< dim
    dec-lt  : ∀ j → j ℕ.< dim → proj₁ (dec j) ℕ.< N × proj₂ (dec j) ℕ.< n

------------------------------------------------------------------------
-- The edge and node parts of a message cat c e h

cat-l : ∀ c e h i → i ℕ.< c → cat c e h i ≡ e i
cat-l (suc c) e h zero    _          = ≡.refl
cat-l (suc c) e h (suc i) (ℕ.s≤s i<) = cat-l c (λ j → e (suc j)) h i i<

cat-r : ∀ c e h i → cat c e h (c ℕ.+ i) ≡ h i
cat-r zero    e h i = ≡.refl
cat-r (suc c) e h i = cat-r c (λ j → e (suc j)) h i

------------------------------------------------------------------------
-- ℓ∞ distance

dP : ℕ → Point → Point → A
dP k p q = maxᵗ k (λ i → ∣ p i - q i ∣)

dP-≥ : ∀ k p q i → i ℕ.< k → ∣ p i - q i ∣ ≤ dP k p q
dP-≥ k p q i i< = maxᵗ-≥ k _ i i<

0≤dP : ∀ k p q → 0# ≤ dP k p q
0≤dP k p q = 0≤maxᵗ k _

dP-≤ : ∀ {k p q δ} → 0# ≤ δ → (∀ i → i ℕ.< k → ∣ p i - q i ∣ ≤ δ) → dP k p q ≤ δ
dP-≤ {k} 0≤δ h = maxᵗ-lub k 0≤δ h

-- 1-Lipschitz in the second argument
dP-lip : ∀ k p {y y′ ε} → 0# ≤ ε → (∀ i → i ℕ.< k → ∣ y i - y′ i ∣ ≤ ε) →
         dP k p y ≤ (dP k p y′ + ε)
dP-lip k p {y} {y′} {ε} 0≤ε h = maxᵗ-lip k {λ i → ∣ p i - y i ∣} {λ i → ∣ p i - y′ i ∣} 0≤ε (λ i i< →
  ∣-∣-tri {p i} {y′ i} {y i} (≤-refl {∣ p i - y′ i ∣})
          (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (y i) (y′ i)) (h i i<)))

------------------------------------------------------------------------
-- The costs

cost¹ : ℕ → ℕ → (ℕ → Edges) → (ℕ → Tuple) → ℕ → ℕ → ℕ → Point → A
cost¹ c d Ea xa a u w y = dP c (Ea a u w) y ⊔ dP d (xa a w) (λ i → y (c ℕ.+ i))

cost² : ℕ → (ℕ → Edges) → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ → Point → A
cost² c Ea idx a u w y = dP c (Ea a u w) y ⊔ y (c ℕ.+ idx a w)

private
  ⊔-lip : ∀ {x x′ y y′ ε} → x ≤ (x′ + ε) → y ≤ (y′ + ε) → (x ⊔ y) ≤ ((x′ ⊔ y′) + ε)
  ⊔-lip {x} {x′} {y} {y′} {ε} p q =
    ⊔-lub (≤-trans p (+-mono-≤ ε (x≤x⊔y x′ y′))) (≤-trans q (+-mono-≤ ε (y≤x⊔y x′ y′)))

cost¹-lip : ∀ c d Ea xa a u w {y y′ ε} → 0# ≤ ε →
            (∀ i → i ℕ.< c ℕ.+ d → ∣ y i - y′ i ∣ ≤ ε) →
            cost¹ c d Ea xa a u w y ≤ (cost¹ c d Ea xa a u w y′ + ε)
cost¹-lip c d Ea xa a u w 0≤ε h =
  ⊔-lip (dP-lip c (Ea a u w) 0≤ε (λ i i< → h i (ℕP.≤-trans i< (ℕP.m≤m+n c d))))
        (dP-lip d (xa a w) 0≤ε (λ i i< → h (c ℕ.+ i) (ℕP.+-monoʳ-< c i<)))

cost²-lip : ∀ c d Ea idx a u w {y y′ ε} → 0# ≤ ε → idx a w ℕ.< d →
            (∀ i → i ℕ.< c ℕ.+ d → ∣ y i - y′ i ∣ ≤ ε) →
            cost² c Ea idx a u w y ≤ (cost² c Ea idx a u w y′ + ε)
cost²-lip c d Ea idx a u w 0≤ε iw< h =
  ⊔-lip (dP-lip c (Ea a u w) 0≤ε (λ i i< → h i (ℕP.≤-trans i< (ℕP.m≤m+n c d))))
        (≤-shift (h (c ℕ.+ idx a w) (ℕP.+-monoʳ-< c iw<)))
