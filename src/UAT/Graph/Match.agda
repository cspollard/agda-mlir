{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Matching distances (UAT.md, phase 8).
--
-- The minimum over the bijections σ of [n] of the largest cost
-- cost j (y (σ j)) of sending slot j to the message y (σ j), written
-- matchD n t cost y, with t an upper bound that every value is clamped
-- to (and the value of the empty minimum).  The minimum runs over all
-- maps [n] → [n] (Fun: one entry at a time, no lists), and a map that
-- is not a bijection (UAT.Graph.Perm.goodB) counts as t.
--
--   match-≤σ        matchD ≤ (max_j cost j (y (σ j))) ⊓ t   for a permutation σ
--   match-≤t        matchD ≤ t
--   0≤match         0 ≤ matchD                              if 0 ≤ t
--   match-perm      matchD y ≤ matchD y′ if y′ w ≡ y (τ w) (w < n), τ a permutation
--   match-sound     matchD < δ ≤ t ⇒ a permutation σ with every cost < δ
--   match-lip       costs within ε of each other ⇒ matchD within ε
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Graph.Match
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Bool.Base using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open IsOrderedHeytingField F hiding (zero)
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; x⊓y≤x; x⊓y≤y; ⊔-<-split; ⊓-<-split; ⊔-cong)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb; ⊔-lub; ⊔-lub-<)
open import Data.Real.Abstract.Field.Lattice F L using (⊓-+-distribʳ)
open import Data.Real.Abstract.Field.Properties F using (+-mono-≤; +-mono-≤-≤)

open import Upstream.Lattice.Properties L using (⊓-mono-≤; ⊔-mono-≤)
open import Upstream.Field.Properties F using (x≤x+y)

open import UAT.Base F L using (Point; Tuple; IsPerm)
open import UAT.Graph.Perm F L

------------------------------------------------------------------------
-- Finite max and min over [n]

maxᵗ : ℕ → (ℕ → A) → A
maxᵗ zero    f = 0#
maxᵗ (suc n) f = maxᵗ n f ⊔ f n

minᵗ : A → ℕ → (ℕ → A) → A
minᵗ t zero    f = t
minᵗ t (suc n) f = minᵗ t n f ⊓ f n

private
  split< : ∀ {n i} → i ℕ.< suc n → i ℕ.< n ⊎ i ≡ n
  split< = ℕP.m<1+n⇒m<n∨m≡n

  ≤-split : ∀ {k i} → k ℕ.≤ i → k ℕ.< i ⊎ k ≡ i
  ≤-split {zero}  {zero}  ℕ.z≤n = inj₂ ≡.refl
  ≤-split {zero}  {suc i} ℕ.z≤n = inj₁ (ℕ.s≤s ℕ.z≤n)
  ≤-split {suc k} {suc i} (ℕ.s≤s p) = go (≤-split p)
    where
    go : _ ⊎ _ → _
    go (inj₁ q)    = inj₁ (ℕ.s≤s q)
    go (inj₂ ≡.refl) = inj₂ ≡.refl

  <suc : ∀ {n i} → i ℕ.< n → i ℕ.< suc n
  <suc = ℕP.m<n⇒m<1+n

maxᵗ-≥ : ∀ n f i → i ℕ.< n → f i ≤ maxᵗ n f
maxᵗ-≥ (suc n) f i i< = go (split< i<)
  where
  go : _ ⊎ _ → _
  go (inj₁ i<n)    = ≤-trans (maxᵗ-≥ n f i i<n) (x≤x⊔y (maxᵗ n f) (f n))
  go (inj₂ ≡.refl) = y≤x⊔y (maxᵗ n f) (f i)

0≤maxᵗ : ∀ n f → 0# ≤ maxᵗ n f
0≤maxᵗ zero    f = ≤-refl
0≤maxᵗ (suc n) f = ≤-trans (0≤maxᵗ n f) (x≤x⊔y (maxᵗ n f) (f n))

maxᵗ-lub : ∀ n {f z} → 0# ≤ z → (∀ i → i ℕ.< n → f i ≤ z) → maxᵗ n f ≤ z
maxᵗ-lub zero    0≤z h = 0≤z
maxᵗ-lub (suc n) 0≤z h = ⊔-lub (maxᵗ-lub n 0≤z (λ i i< → h i (<suc i<))) (h n (ℕP.n<1+n n))

maxᵗ-lub< : ∀ n {f z} → 0# < z → (∀ i → i ℕ.< n → f i < z) → maxᵗ n f < z
maxᵗ-lub< zero    0<z h = 0<z
maxᵗ-lub< (suc n) 0<z h = ⊔-lub-< (maxᵗ-lub< n 0<z (λ i i< → h i (<suc i<))) (h n (ℕP.n<1+n n))

maxᵗ-≡ : ∀ n {f g} → (∀ i → i ℕ.< n → f i ≡ g i) → maxᵗ n f ≡ maxᵗ n g
maxᵗ-≡ zero    h = ≡.refl
maxᵗ-≡ (suc n) h = ≡.cong₂ _⊔_ (maxᵗ-≡ n (λ i i< → h i (<suc i<))) (h n (ℕP.n<1+n n))

maxᵗ-lip : ∀ n {f g ε} → 0# ≤ ε → (∀ i → i ℕ.< n → f i ≤ (g i + ε)) →
           maxᵗ n f ≤ (maxᵗ n g + ε)
maxᵗ-lip zero    {ε = ε} 0≤ε h = ≤-respʳ-≈ (sym (+-identityˡ ε)) 0≤ε
maxᵗ-lip (suc n) {f} {g} {ε} 0≤ε h =
  ⊔-lub (≤-trans (maxᵗ-lip n 0≤ε (λ i i< → h i (<suc i<)))
                 (+-mono-≤ ε (x≤x⊔y (maxᵗ n g) (g n))))
        (≤-trans (h n (ℕP.n<1+n n)) (+-mono-≤ ε (y≤x⊔y (maxᵗ n g) (g n))))

-- Maximum with a base value b (the value over the empty range)
supᵗ : A → ℕ → (ℕ → A) → A
supᵗ b zero    f = b
supᵗ b (suc n) f = supᵗ b n f ⊔ f n

supᵗ-≥ : ∀ b n f i → i ℕ.< n → f i ≤ supᵗ b n f
supᵗ-≥ b (suc n) f i i< = go (split< i<)
  where
  go : _ ⊎ _ → _
  go (inj₁ i<n)    = ≤-trans (supᵗ-≥ b n f i i<n) (x≤x⊔y (supᵗ b n f) (f n))
  go (inj₂ ≡.refl) = y≤x⊔y (supᵗ b n f) (f i)

supᵗ-lub : ∀ b n {f z} → b ≤ z → (∀ i → i ℕ.< n → f i ≤ z) → supᵗ b n f ≤ z
supᵗ-lub b zero    b≤z h = b≤z
supᵗ-lub b (suc n) b≤z h = ⊔-lub (supᵗ-lub b n b≤z (λ i i< → h i (<suc i<))) (h n (ℕP.n<1+n n))

supᵗ-lip : ∀ b n {f g ε} → 0# ≤ ε → (∀ i → i ℕ.< n → f i ≤ (g i + ε)) →
           supᵗ b n f ≤ (supᵗ b n g + ε)
supᵗ-lip b zero    {ε = ε} 0≤ε h = ≤-respʳ-≈ refl (≤-respʳ-≈ refl (x≤x+y 0≤ε))
  where
  ≤-trans-+ : ∀ x ε → 0# ≤ ε → x ≤ (x + ε)
  ≤-trans-+ x ε 0≤ε = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤-≤ {x} {x} {0#} ≤-refl 0≤ε)
supᵗ-lip b (suc n) {f} {g} {ε} 0≤ε h =
  ⊔-lub (≤-trans (supᵗ-lip b n 0≤ε (λ i i< → h i (<suc i<)))
                 (+-mono-≤ ε (x≤x⊔y (supᵗ b n g) (g n))))
        (≤-trans (h n (ℕP.n<1+n n)) (+-mono-≤ ε (y≤x⊔y (supᵗ b n g) (g n))))

supᵗ-cong : ∀ b n {f g} → (∀ i → i ℕ.< n → f i ≈ g i) → supᵗ b n f ≈ supᵗ b n g
supᵗ-cong b zero    h = refl
supᵗ-cong b (suc n) h = ⊔-cong (supᵗ-cong b n (λ i i< → h i (<suc i<))) (h n (ℕP.n<1+n n))

minᵗ-≤ : ∀ t n f i → i ℕ.< n → minᵗ t n f ≤ f i
minᵗ-≤ t (suc n) f i i< = go (split< i<)
  where
  go : _ ⊎ _ → _
  go (inj₁ i<n)    = ≤-trans (x⊓y≤x (minᵗ t n f) (f n)) (minᵗ-≤ t n f i i<n)
  go (inj₂ ≡.refl) = x⊓y≤y (minᵗ t n f) (f i)

minᵗ-≤t : ∀ t n f → minᵗ t n f ≤ t
minᵗ-≤t t zero    f = ≤-refl
minᵗ-≤t t (suc n) f = ≤-trans (x⊓y≤x (minᵗ t n f) (f n)) (minᵗ-≤t t n f)

minᵗ-glb : ∀ t n {f z} → z ≤ t → (∀ i → i ℕ.< n → z ≤ f i) → z ≤ minᵗ t n f
minᵗ-glb t zero    z≤t h = z≤t
minᵗ-glb t (suc n) z≤t h = ⊓-glb (minᵗ-glb t n z≤t (λ i i< → h i (<suc i<))) (h n (ℕP.n<1+n n))

minᵗ-split : ∀ t n {f δ} → minᵗ t n f < δ → (Σ[ i ∈ ℕ ] (i ℕ.< n × f i < δ)) ⊎ t < δ
minᵗ-split t zero    m<δ = inj₂ m<δ
minᵗ-split t (suc n) m<δ = go (⊓-<-split m<δ)
  where
  go : _ ⊎ _ → _
  go (inj₁ p) = case (minᵗ-split t n p)
    where
    case : _ ⊎ _ → _
    case (inj₁ (i , i< , q)) = inj₁ (i , <suc i< , q)
    case (inj₂ q) = inj₂ q
  go (inj₂ q) = inj₁ (n , ℕP.n<1+n n , q)

minᵗ-lip : ∀ t t′ n {f g ε} → 0# ≤ ε → t ≤ (t′ + ε) → (∀ i → i ℕ.< n → f i ≤ (g i + ε)) →
           minᵗ t n f ≤ (minᵗ t′ n g + ε)
minᵗ-lip t t′ zero    0≤ε p h = p
minᵗ-lip t t′ (suc n) {f} {g} {ε} 0≤ε p h =
  ≤-trans (⊓-mono-≤ (minᵗ-lip t t′ n 0≤ε p (λ i i< → h i (<suc i<))) (h n (ℕP.n<1+n n)))
          (≤-respʳ-≈ (⊓-+-distribʳ (minᵗ t′ n g) (g n) ε) ≤-refl′)
  where
  ≤-refl′ : ((minᵗ t′ n g + ε) ⊓ (g n + ε)) ≤ ((minᵗ t′ n g + ε) ⊓ (g n + ε))
  ≤-refl′ = ≤-refl

------------------------------------------------------------------------
-- The minimum over all maps [n] → [n], one entry at a time

updD : (ℕ → ℕ) → ℕ → (i : ℕ) → {k : ℕ} → Dec (i ≡ k) → ℕ
updD f j i (yes _) = j
updD f j i (no _)  = f i

-- f with the value at k replaced by j
upd : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
upd f k j i = updD f j i (i ℕP.≟ k)

updD-yes : ∀ f j i {k} (d : Dec (i ≡ k)) → i ≡ k → updD f j i d ≡ j
updD-yes f j i (yes _) _  = ≡.refl
updD-yes f j i (no ¬p) p  = ⊥-elim (¬p p)

updD-no : ∀ f j i {k} (d : Dec (i ≡ k)) → (i ≡ k → ⊥) → updD f j i d ≡ f i
updD-no f j i (yes p) ¬p = ⊥-elim (¬p p)
updD-no f j i (no _)  ¬p = ≡.refl

upd-at : ∀ f k j → upd f k j k ≡ j
upd-at f k j = updD-yes f j k (k ℕP.≟ k) ≡.refl

upd-ne : ∀ f k j i → k ℕ.< i → upd f k j i ≡ f i
upd-ne f k j i k<i = updD-no f j i (i ℕP.≟ k) (λ e → ℕP.<-irrefl (≡.sym e) k<i)

Fun : ℕ → A → ((ℕ → ℕ) → A) → ℕ → (ℕ → ℕ) → A
Fun n t g zero    f = g f
Fun n t g (suc k) f = minᵗ t n (λ j → Fun n t g k (upd f k j))

module _ (n : ℕ) (t : A) (g : (ℕ → ℕ) → A) where

  -- g only sees [n]
  Ext : Set ℓ₃
  Ext = ∀ f f′ → (∀ i → i ℕ.< n → f i ≡ f′ i) → g f ≤ g f′

  Fun-≤ : Ext → ∀ k f f′ → (∀ i → i ℕ.< k → f′ i ℕ.< n) → (∀ i → k ℕ.≤ i → f′ i ≡ f i) →
          Fun n t g k f ≤ g f′
  Fun-≤ ext zero    f f′ b ag = ext f f′ (λ i _ → ≡.sym (ag i ℕ.z≤n))
  Fun-≤ ext (suc k) f f′ b ag =
    ≤-trans (minᵗ-≤ t n _ (f′ k) (b k (ℕP.n<1+n k)))
            (Fun-≤ ext k (upd f k (f′ k)) f′ (λ i i< → b i (<suc i<)) ag′)
    where
    ag′ : ∀ i → k ℕ.≤ i → f′ i ≡ upd f k (f′ k) i
    ag′ i k≤i = go (≤-split k≤i)
      where
      go : k ℕ.< i ⊎ k ≡ i → _
      go (inj₁ k<i)    = ≡.trans (ag i k<i) (≡.sym (upd-ne f k (f′ k) i k<i))
      go (inj₂ ≡.refl) = ≡.sym (upd-at f k (f′ k))

  Fun-glb : ∀ k f z → z ≤ t →
            (∀ f′ → (∀ i → i ℕ.< k → f′ i ℕ.< n) → (∀ i → k ℕ.≤ i → f′ i ≡ f i) → z ≤ g f′) →
            z ≤ Fun n t g k f
  Fun-glb zero    f z z≤t h = h f (λ _ ()) (λ _ _ → ≡.refl)
  Fun-glb (suc k) f z z≤t h = minᵗ-glb t n z≤t (λ j j< → Fun-glb k (upd f k j) z z≤t (λ f′ b ag →
    h f′ (b′ j j< f′ b ag) (ag′ j f′ ag)))
    where
    b′ : ∀ j → j ℕ.< n → ∀ f′ → (∀ i → i ℕ.< k → f′ i ℕ.< n) →
         (∀ i → k ℕ.≤ i → f′ i ≡ upd f k j i) → ∀ i → i ℕ.< suc k → f′ i ℕ.< n
    b′ j j< f′ b ag i i< = go (split< i<)
      where
      go : _ ⊎ _ → _
      go (inj₁ i<k)    = b i i<k
      go (inj₂ ≡.refl) = ≡.subst (ℕ._< n) (≡.sym (≡.trans (ag i ℕP.≤-refl) (upd-at f i j))) j<
    ag′ : ∀ j f′ → (∀ i → k ℕ.≤ i → f′ i ≡ upd f k j i) → ∀ i → suc k ℕ.≤ i → f′ i ≡ f i
    ag′ j f′ ag i k<i = ≡.trans (ag i (ℕP.<⇒≤ k<i)) (upd-ne f k j i k<i)

  Fun-split : ∀ k f {δ} → Fun n t g k f < δ →
              (Σ[ f′ ∈ (ℕ → ℕ) ] ((∀ i → i ℕ.< k → f′ i ℕ.< n) ×
                 (∀ i → k ℕ.≤ i → f′ i ≡ f i) × g f′ < δ)) ⊎ t < δ
  Fun-split zero    f p = inj₁ (f , (λ _ ()) , (λ _ _ → ≡.refl) , p)
  Fun-split (suc k) f p = go (minᵗ-split t n p)
    where
    go : _ ⊎ _ → _
    go (inj₂ q) = inj₂ q
    go (inj₁ (j , j< , q)) = case (Fun-split k (upd f k j) q)
      where
      case : _ ⊎ _ → _
      case (inj₂ r) = inj₂ r
      case (inj₁ (f′ , b , ag , r)) =
        inj₁ (f′ , b′ , (λ i k<i → ≡.trans (ag i (ℕP.<⇒≤ k<i)) (upd-ne f k j i k<i)) , r)
        where
        b′ : ∀ i → i ℕ.< suc k → f′ i ℕ.< n
        b′ i i< = go′ (split< i<)
          where
          go′ : _ ⊎ _ → _
          go′ (inj₁ i<k)    = b i i<k
          go′ (inj₂ ≡.refl) = ≡.subst (ℕ._< n) (≡.sym (≡.trans (ag i ℕP.≤-refl) (upd-at f i j))) j<

Fun-≤t : ∀ n t g → (∀ f → g f ≤ t) → ∀ k f → Fun n t g k f ≤ t
Fun-≤t n t g gt zero    f = gt f
Fun-≤t n t g gt (suc k) f = minᵗ-≤t t n _

Fun-lip : ∀ n t t′ g g′ {ε} → 0# ≤ ε → t ≤ (t′ + ε) → (∀ f → g f ≤ (g′ f + ε)) →
          ∀ k f → Fun n t g k f ≤ (Fun n t′ g′ k f + ε)
Fun-lip n t t′ g g′ 0≤ε p h zero    f = h f
Fun-lip n t t′ g g′ 0≤ε p h (suc k) f =
  minᵗ-lip t t′ n 0≤ε p (λ j _ → Fun-lip n t t′ g g′ 0≤ε p h k (upd f k j))

------------------------------------------------------------------------
-- The matching distance

private
  if-T : ∀ b {x y : A} → T b → (if b then x else y) ≡ x
  if-T true p = ≡.refl

  if-≤ : ∀ b {x y z : A} → (T b → x ≤ z) → y ≤ z → (if b then x else y) ≤ z
  if-≤ true  p q = p _
  if-≤ false p q = q

  if-≥ : ∀ b {x y z : A} → (T b → z ≤ x) → z ≤ y → z ≤ (if b then x else y)
  if-≥ true  p q = p _
  if-≥ false p q = q

  if-< : ∀ b {x y z : A} → (if b then x else y) < z → (T b × x < z) ⊎ y < z
  if-< true  p = inj₁ (_ , p)
  if-< false p = inj₂ p

  ≡-≤ : ∀ {x y : A} → x ≡ y → x ≤ y
  ≡-≤ ≡.refl = ≤-refl

  if-lip : ∀ b {x y x′ y′ ε : A} → (T b → x ≤ (x′ + ε)) → y ≤ (y′ + ε) →
           (if b then x else y) ≤ ((if b then x′ else y′) + ε)
  if-lip true  p q = p _
  if-lip false p q = q

  restrD : (n : ℕ) → (ℕ → ℕ) → (i : ℕ) → Dec (i ℕ.< n) → ℕ
  restrD n σ i (yes _) = σ i
  restrD n σ i (no _)  = 0

  restr : ℕ → (ℕ → ℕ) → ℕ → ℕ
  restr n σ i = restrD n σ i (i ℕP.<? n)

  restr-in : ∀ n σ i → i ℕ.< n → restr n σ i ≡ σ i
  restr-in n σ i i< = go (i ℕP.<? n)
    where
    go : (d : Dec (i ℕ.< n)) → restrD n σ i d ≡ σ i
    go (yes _)  = ≡.refl
    go (no ¬i<) = ⊥-elim (¬i< i<)

  restr-out : ∀ n σ i → n ℕ.≤ i → restr n σ i ≡ 0
  restr-out n σ i n≤i = go (i ℕP.<? n)
    where
    go : (d : Dec (i ℕ.< n)) → restrD n σ i d ≡ 0
    go (yes i<) = ⊥-elim (ℕP.<⇒≱ i< n≤i)
    go (no _)   = ≡.refl

module _ (n : ℕ) (t : A) (cost : ℕ → Point → A) where

  gD : Tuple → (ℕ → ℕ) → A
  gD y f = if goodB n f then (maxᵗ n (λ j → cost j (y (f j))) ⊓ t) else t

  matchD : Tuple → A
  matchD y = Fun n t (gD y) n (λ _ → 0)

  gD-ext : ∀ y → Ext n t (gD y)
  gD-ext y f f′ h = ≡.subst (λ z → gD y f ≤ z) e ≤-refl
    where
    e : gD y f ≡ gD y f′
    e = ≡.cong₂ (λ b m → if b then (m ⊓ t) else t) (goodB-cong n h)
          (maxᵗ-≡ n (λ j j< → ≡.cong (λ k → cost j (y k)) (h j j<)))

  gD-≤t : ∀ y f → gD y f ≤ t
  gD-≤t y f = if-≤ (goodB n f) (λ _ → x⊓y≤y _ t) ≤-refl

  -- a permutation σ gives an upper bound
  match-≤σ : ∀ y σ → IsPerm n σ → matchD y ≤ (maxᵗ n (λ j → cost j (y (σ j))) ⊓ t)
  match-≤σ y σ p =
    ≤-trans (Fun-≤ n t (gD y) (gD-ext y) n (λ _ → 0) (restr n σ)
               (λ i i< → ≡.subst (ℕ._< n) (≡.sym (restr-in n σ i i<)) (IsPerm.maps p i i<))
               (λ i n≤i → restr-out n σ i n≤i))
      (≤-trans (gD-ext y (restr n σ) σ (restr-in n σ))
               (≡-≤ (if-T (goodB n σ) (IsPerm⇒goodB n σ p))))

  match-≤t : ∀ y → matchD y ≤ t
  match-≤t y = Fun-≤t n t (gD y) (gD-≤t y) n (λ _ → 0)

  0≤match : 0# ≤ t → ∀ y → 0# ≤ matchD y
  0≤match 0≤t y = Fun-glb n t (gD y) n (λ _ → 0) 0# 0≤t (λ f′ _ _ →
    if-≥ (goodB n f′) (λ _ → ⊓-glb (0≤maxᵗ n _) 0≤t) 0≤t)

  -- relabelling the messages by a permutation cannot lower the distance
  match-perm : ∀ y y′ τ → IsPerm n τ → (∀ w → w ℕ.< n → y′ w ≡ y (τ w)) → matchD y ≤ matchD y′
  match-perm y y′ τ pτ h = Fun-glb n t (gD y′) n (λ _ → 0) (matchD y) (match-≤t y) (λ f′ b ag →
    if-≥ (goodB n f′) (λ good → bound f′ (goodB⇒IsPerm n f′ good)) (match-≤t y))
    where
    bound : ∀ f′ → IsPerm n f′ → matchD y ≤ (maxᵗ n (λ j → cost j (y′ (f′ j))) ⊓ t)
    bound f′ pf =
      ≤-trans (match-≤σ y (λ i → τ (f′ i)) (IsPerm-∘ pτ pf))
        (⊓-mono-≤ (≡-≤ (maxᵗ-≡ n (λ j j< →
                    ≡.cong (cost j) (≡.sym (h (f′ j) (IsPerm.maps pf j j<)))))) ≤-refl)

  -- strict bounds come from a permutation
  match-sound : ∀ y {δ} → δ ≤ t → matchD y < δ →
                Σ[ σ ∈ (ℕ → ℕ) ] (IsPerm n σ × ∀ j → j ℕ.< n → cost j (y (σ j)) < δ)
  match-sound y {δ} δ≤t m<δ = go (Fun-split n t (gD y) n (λ _ → 0) m<δ)
    where
    go : _ ⊎ _ → _
    go (inj₂ t<δ) = ⊥-elim (δ≤t t<δ)
    go (inj₁ (f′ , b , ag , q)) = go′ (if-< (goodB n f′) q)
      where
      go′ : _ ⊎ _ → _
      go′ (inj₂ t<δ) = ⊥-elim (δ≤t t<δ)
      go′ (inj₁ (good , r)) = f′ , goodB⇒IsPerm n f′ good , λ j j< → bound (⊓-<-split r) j j<
        where
        bound : _ ⊎ _ → ∀ j → j ℕ.< n → cost j (y (f′ j)) < δ
        bound (inj₂ t<δ) j j< = ⊥-elim (δ≤t t<δ)
        bound (inj₁ m<) j j< = ≤-<-trans (maxᵗ-≥ n _ j j<) m<

  -- Lipschitz in the messages
  match-lip : ∀ y y′ {ε} → 0# ≤ ε →
              (∀ j w → j ℕ.< n → w ℕ.< n → cost j (y w) ≤ (cost j (y′ w) + ε)) →
              matchD y ≤ (matchD y′ + ε)
  match-lip y y′ {ε} 0≤ε h =
    Fun-lip n t t (gD y) (gD y′) 0≤ε (x≤x+y 0≤ε) gl n (λ _ → 0)
    where
    gl : ∀ f → gD y f ≤ (gD y′ f + ε)
    gl f = if-lip (goodB n f) good-case (x≤x+y 0≤ε)
      where
      good-case : T (goodB n f) → (maxᵗ n (λ j → cost j (y (f j))) ⊓ t) ≤ ((maxᵗ n (λ j → cost j (y′ (f j))) ⊓ t) + ε)
      good-case good =
        ≤-trans (⊓-mono-≤ (maxᵗ-lip n 0≤ε (λ j j< → h j (f j) j< (IsPerm.maps (goodB⇒IsPerm n f good) j j<)))
                        (x≤x+y 0≤ε))
                (≤-respʳ-≈ (⊓-+-distribʳ (maxᵗ n (λ j → cost j (y′ (f j)))) t ε) ≤-refl)

  match-sym : ∀ y σ → IsPerm n σ → matchD (λ i → y (σ i)) ≈ matchD y
  match-sym y σ p = ≤-antisym
    (match-perm (λ i → y (σ i)) y (IsPerm.inv p) (IsPerm-inv p)
       (λ w w< → ≡.cong y (≡.sym (IsPerm.σ∘inv p w w<))))
    (match-perm y (λ i → y (σ i)) σ p (λ w w< → ≡.refl))
