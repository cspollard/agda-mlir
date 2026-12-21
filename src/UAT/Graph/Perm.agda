{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A decidable test for permutations of [N] (UAT.md, phase 8).
--
--   goodB N f          true iff f maps [N] into [N], injectively and
--                      onto: a Boolean, so that a minimum over all maps
--                      can ignore the maps that fail it
--   goodB⇒IsPerm       goodB N f is true ⇒ IsPerm N f
--   IsPerm⇒goodB       IsPerm N f ⇒ goodB N f is true
--   goodB-cong         goodB N f depends only on f on [N]
--   good-∘             the composite of two good maps is good
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Graph.Perm
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; T)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≡ᵇ_; _<ᵇ_)
open import Data.Nat.Properties using (≡ᵇ⇒≡; ≡⇒≡ᵇ; <ᵇ⇒<; <⇒<ᵇ)
import Data.Nat.Properties as ℕP
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import UAT.Base F L using (IsPerm)

------------------------------------------------------------------------
-- Boolean connectives

∧-split : ∀ x y → T (x ∧ y) → T x × T y
∧-split true  y p = tt , p
∧-split false y ()

∧-join : ∀ {x y} → T x → T y → T (x ∧ y)
∧-join {true} {y} _ q = q

∨-left : ∀ {x} y → T x → T (x ∨ y)
∨-left {true} y _ = tt

∨-right : ∀ x {y} → T y → T (x ∨ y)
∨-right true  _ = tt
∨-right false q = q

∨-split : ∀ x y → T (x ∨ y) → T x ⊎ T y
∨-split true  y p = inj₁ tt
∨-split false y p = inj₂ p

impl-sound : ∀ x y → T (not x ∨ y) → T x → T y
impl-sound true  y p _ = p
impl-sound false y p ()

impl-complete : ∀ x y → (T x → T y) → T (not x ∨ y)
impl-complete true  y f = f tt
impl-complete false y f = tt

------------------------------------------------------------------------
-- Bounded quantifiers

allB : ℕ → (ℕ → Bool) → Bool
allB zero    p = true
allB (suc n) p = allB n p ∧ p n

anyB : ℕ → (ℕ → Bool) → Bool
anyB zero    p = false
anyB (suc n) p = anyB n p ∨ p n

allB-sound : ∀ n p → T (allB n p) → ∀ i → i ℕ.< n → T (p i)
allB-sound (suc n) p h i i< = go (ℕP.m<1+n⇒m<n∨m≡n i<)
  where
  go : _ ⊎ _ → _
  go (inj₁ i<n)  = allB-sound n p (proj₁ (∧-split (allB n p) (p n) h)) i i<n
  go (inj₂ ≡.refl) = proj₂ (∧-split (allB n p) (p n) h)

allB-complete : ∀ n p → (∀ i → i ℕ.< n → T (p i)) → T (allB n p)
allB-complete zero    p h = tt
allB-complete (suc n) p h =
  ∧-join (allB-complete n p (λ i i< → h i (ℕP.m<n⇒m<1+n i<))) (h n (ℕP.n<1+n n))

anyB-sound : ∀ n p → T (anyB n p) → Σ[ i ∈ ℕ ] (i ℕ.< n × T (p i))
anyB-sound (suc n) p h = go (∨-split (anyB n p) (p n) h)
  where
  go : T (anyB n p) ⊎ T (p n) → _
  go (inj₁ q) = let i , i< , t = anyB-sound n p q in i , ℕP.m<n⇒m<1+n i< , t
  go (inj₂ q) = n , ℕP.n<1+n n , q

anyB-complete : ∀ n p i → i ℕ.< n → T (p i) → T (anyB n p)
anyB-complete (suc n) p i i< t = go (ℕP.m<1+n⇒m<n∨m≡n i<)
  where
  go : _ ⊎ _ → _
  go (inj₁ i<n)    = ∨-left (p n) (anyB-complete n p i i<n t)
  go (inj₂ ≡.refl) = ∨-right (anyB n p) t

allB-cong : ∀ n {p q} → (∀ i → i ℕ.< n → p i ≡ q i) → allB n p ≡ allB n q
allB-cong zero    h = ≡.refl
allB-cong (suc n) h = ≡.cong₂ _∧_ (allB-cong n (λ i i< → h i (ℕP.m<n⇒m<1+n i<))) (h n (ℕP.n<1+n n))

anyB-cong : ∀ n {p q} → (∀ i → i ℕ.< n → p i ≡ q i) → anyB n p ≡ anyB n q
anyB-cong zero    h = ≡.refl
anyB-cong (suc n) h = ≡.cong₂ _∨_ (anyB-cong n (λ i i< → h i (ℕP.m<n⇒m<1+n i<))) (h n (ℕP.n<1+n n))

------------------------------------------------------------------------
-- The test

goodB : ℕ → (ℕ → ℕ) → Bool
goodB n f =
  allB n (λ i → f i <ᵇ n) ∧
  (allB n (λ i → allB n (λ j → not (f i ≡ᵇ f j) ∨ (i ≡ᵇ j))) ∧
   allB n (λ j → anyB n (λ i → f i ≡ᵇ j)))

goodB-cong : ∀ n {f g} → (∀ i → i ℕ.< n → f i ≡ g i) → goodB n f ≡ goodB n g
goodB-cong n {f} {g} h =
  ≡.cong₂ _∧_ (allB-cong n (λ i i< → ≡.cong (_<ᵇ n) (h i i<)))
    (≡.cong₂ _∧_
      (allB-cong n (λ i i< → allB-cong n (λ j j< →
         ≡.cong₂ (λ x y → not (x ≡ᵇ y) ∨ (i ≡ᵇ j)) (h i i<) (h j j<))))
      (allB-cong n (λ j j< → anyB-cong n (λ i i< → ≡.cong (_≡ᵇ j) (h i i<)))))

goodB⇒IsPerm : ∀ n f → T (goodB n f) → IsPerm n f
goodB⇒IsPerm n f t = record
  { inv = inv ; maps = maps ; inv-maps = λ j j< → proj₁ (inv-ok j (j ℕP.<? n) j<)
  ; σ∘inv = λ j j< → σ∘inv j j< ; inv∘σ = λ i i< → inv∘σ i i< }
  where
  P₁ P₂ P₃ : Bool
  P₁ = allB n (λ i → f i <ᵇ n)
  P₂ = allB n (λ i → allB n (λ j → not (f i ≡ᵇ f j) ∨ (i ≡ᵇ j)))
  P₃ = allB n (λ j → anyB n (λ i → f i ≡ᵇ j))
  t₁ : T P₁
  t₁ = proj₁ (∧-split P₁ (P₂ ∧ P₃) t)
  t₂ : T P₂
  t₂ = proj₁ (∧-split P₂ P₃ (proj₂ (∧-split P₁ (P₂ ∧ P₃) t)))
  t₃ : T P₃
  t₃ = proj₂ (∧-split P₂ P₃ (proj₂ (∧-split P₁ (P₂ ∧ P₃) t)))

  maps : ∀ i → i ℕ.< n → f i ℕ.< n
  maps i i< = <ᵇ⇒< (f i) n (allB-sound n _ t₁ i i<)

  inj : ∀ i j → i ℕ.< n → j ℕ.< n → f i ≡ f j → i ≡ j
  inj i j i< j< e =
    ≡ᵇ⇒≡ i j (impl-sound (f i ≡ᵇ f j) (i ≡ᵇ j)
                (allB-sound n _ (allB-sound n _ t₂ i i<) j j<) (≡⇒≡ᵇ (f i) (f j) e))

  surj : ∀ j → j ℕ.< n → Σ[ i ∈ ℕ ] (i ℕ.< n × f i ≡ j)
  surj j j< = let i , i< , e = anyB-sound n (λ i → f i ≡ᵇ j) (allB-sound n (λ j → anyB n (λ i → f i ≡ᵇ j)) t₃ j j<)
              in i , i< , ≡ᵇ⇒≡ (f i) j e

  -- the inverse: the least preimage is not needed, any one will do,
  -- chosen for every j; for j ≥ n it is 0
  invAux : ∀ j → Dec (j ℕ.< n) → ℕ
  invAux j (yes j<) = proj₁ (surj j j<)
  invAux j (no _)   = 0

  inv : ℕ → ℕ
  inv j = invAux j (j ℕP.<? n)

  inv-ok : ∀ j (d : Dec (j ℕ.< n)) → (j< : j ℕ.< n) → invAux j d ℕ.< n × f (invAux j d) ≡ j
  inv-ok j (yes j<′) j< = proj₁ (proj₂ (surj j j<′)) , proj₂ (proj₂ (surj j j<′))
  inv-ok j (no ¬j<)  j< = ⊥-elim (¬j< j<)

  σ∘inv : ∀ j → j ℕ.< n → f (inv j) ≡ j
  σ∘inv j j< = proj₂ (inv-ok j (j ℕP.<? n) j<)

  inv∘σ : ∀ i → i ℕ.< n → inv (f i) ≡ i
  inv∘σ i i< =
    inj (inv (f i)) i (proj₁ (inv-ok (f i) (f i ℕP.<? n) (maps i i<))) i<
        (proj₂ (inv-ok (f i) (f i ℕP.<? n) (maps i i<)))

IsPerm⇒goodB : ∀ n f → IsPerm n f → T (goodB n f)
IsPerm⇒goodB n f p =
  ∧-join {allB n (λ i → f i <ᵇ n)} {_}
    (allB-complete n (λ i → f i <ᵇ n) (λ i i< → <⇒<ᵇ (maps i i<)))
    (∧-join {allB n (λ i → allB n (λ j → not (f i ≡ᵇ f j) ∨ (i ≡ᵇ j)))} {_}
      (allB-complete n _ (λ i i< → allB-complete n _ (λ j j< →
         impl-complete (f i ≡ᵇ f j) (i ≡ᵇ j) (λ h → ≡⇒≡ᵇ i j (inj i j i< j< (≡ᵇ⇒≡ (f i) (f j) h))))))
      (allB-complete n (λ j → anyB n (λ i → f i ≡ᵇ j)) (λ j j< →
         anyB-complete n (λ i → f i ≡ᵇ j) (inv j) (inv-maps j j<) (≡⇒≡ᵇ (f (inv j)) j (σ∘inv j j<)))))
  where
  open IsPerm p
  inj : ∀ i j → i ℕ.< n → j ℕ.< n → f i ≡ f j → i ≡ j
  inj i j i< j< e = ≡.trans (≡.sym (inv∘σ i i<)) (≡.trans (≡.cong inv e) (inv∘σ j j<))

IsPerm-inv : ∀ {n f} (p : IsPerm n f) → IsPerm n (IsPerm.inv p)
IsPerm-inv {f = f} p = record
  { inv = f ; maps = inv-maps ; inv-maps = maps ; σ∘inv = inv∘σ ; inv∘σ = σ∘inv }
  where open IsPerm p

IsPerm-∘ : ∀ {n f g} → IsPerm n f → IsPerm n g → IsPerm n (λ i → f (g i))
IsPerm-∘ {f = f} {g} pf pg = record
  { inv = λ j → pg.inv (pf.inv j)
  ; maps = λ i i< → pf.maps (g i) (pg.maps i i<)
  ; inv-maps = λ j j< → pg.inv-maps (pf.inv j) (pf.inv-maps j j<)
  ; σ∘inv = λ j j< → ≡.trans (≡.cong f (pg.σ∘inv (pf.inv j) (pf.inv-maps j j<))) (pf.σ∘inv j j<)
  ; inv∘σ = λ i i< → ≡.trans (≡.cong pg.inv (pf.inv∘σ (g i) (pg.maps i i<))) (pg.inv∘σ i i<)
  }
  where
  module pf = IsPerm pf
  module pg = IsPerm pg
