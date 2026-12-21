{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Rounds that compute distances to reference graphs (UAT.md, phase 8).
--
-- States are vectors of dim distances in [0, 1], one for every
-- reference node (a, u) at coordinate idx a u.
--
--   G¹ y j    first round: the matching distance of the messages y to
--             the neighbours of the reference node dec j (cost¹)
--   G² y j    later rounds (cost²: the state part of a message is
--             read at the neighbour's coordinate)
--   st r E x  the states after r + 1 rounds
--
--   st-complete   WL~ (r + 1) δ (Ea a) E … u v ⇒ st r E x v (idx a u) ≤ δ
--   st-sound      st r E x v (idx a u) < δ ≤ 1 ⇒ WL~ (r + 1) δ (Ea a) E … u v
--
-- so a state coordinate measures refinement up to δ against the
-- reference graph, with the same δ at every level.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Graph.RefRounds
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F hiding (zero)
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; x⊓y≤x)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

open import UAT.Base F L using (Point; Close; Tuple; IsPerm)
open import UAT.Graph.Base F L using (Edges; cat)
open import UAT.Net.Graph F L using (msgs)
open import UAT.Graph.Match F L
open import UAT.Graph.Ref F L
open import UAT.Graph.Converse F L using (WL~)

------------------------------------------------------------------------
-- Costs of actual messages

dP-cat-l : ∀ c p e h → dP c p (cat c e h) ≡ dP c p e
dP-cat-l c p e h = maxᵗ-≡ c (λ i i< → ≡.cong (λ z → ∣ p i - z ∣) (cat-l c e h i i<))

dP-cat-r : ∀ c d p e h → dP d p (λ i → cat c e h (c ℕ.+ i)) ≡ dP d p h
dP-cat-r c d p e h = maxᵗ-≡ d (λ i i< → ≡.cong (λ z → ∣ p i - z ∣) (cat-r c e h i))

cost¹-cat : ∀ c d Ea xa a u w e h →
            cost¹ c d Ea xa a u w (cat c e h) ≡ (dP c (Ea a u w) e ⊔ dP d (xa a w) h)
cost¹-cat c d Ea xa a u w e h =
  ≡.cong₂ _⊔_ (dP-cat-l c (Ea a u w) e h) (dP-cat-r c d (xa a w) e h)

cost²-cat : ∀ c Ea idx a u w e h →
            cost² c Ea idx a u w (cat c e h) ≡ (dP c (Ea a u w) e ⊔ h (idx a w))
cost²-cat c Ea idx a u w e h = ≡.cong₂ _⊔_ (dP-cat-l c (Ea a u w) e h) (cat-r c e h (idx a w))

------------------------------------------------------------------------
-- The rounds

module _ (c n d : ℕ) (Ly : Layout n) (Ea : ℕ → Edges) (xa : ℕ → Tuple) where
  open Layout Ly

  G¹ G² : Tuple → Point
  G¹ y j = matchD n 1# (cost¹ c d Ea xa (proj₁ (dec j)) (proj₂ (dec j))) y
  G² y j = matchD n 1# (cost² c Ea idx (proj₁ (dec j)) (proj₂ (dec j))) y

  st : ℕ → Edges → Tuple → Tuple
  st zero    E x v = G¹ (msgs c E x v)
  st (suc r) E x v = G² (msgs c E (st r E x) v)

  G¹-at : ∀ a u y → u ℕ.< n → G¹ y (idx a u) ≡ matchD n 1# (cost¹ c d Ea xa a u) y
  G¹-at a u y u< = ≡.cong (λ p → matchD n 1# (cost¹ c d Ea xa (proj₁ p) (proj₂ p)) y) (dec-idx a u u<)

  G²-at : ∀ a u y → u ℕ.< n → G² y (idx a u) ≡ matchD n 1# (cost² c Ea idx a u) y
  G²-at a u y u< = ≡.cong (λ p → matchD n 1# (cost² c Ea idx (proj₁ p) (proj₂ p)) y) (dec-idx a u u<)

  private
    ≡-≤ : ∀ {x y : A} → x ≡ y → x ≤ y
    ≡-≤ ≡.refl = ≤-refl

    ≡-< : ∀ {x y z : A} → x ≡ y → x < z → y < z
    ≡-< ≡.refl p = p

  st-complete : ∀ r a u v {E x δ} → u ℕ.< n → 0# ≤ δ →
                WL~ n c d (suc r) δ (Ea a) E (xa a) x u v → st r E x v (idx a u) ≤ δ
  st-complete zero a u v {E} {x} {δ} u< 0≤δ (π , p , f) =
    ≤-trans (≡-≤ (G¹-at a u (msgs c E x v) u<))
      (≤-trans (match-≤σ n 1# (cost¹ c d Ea xa a u) (msgs c E x v) π p)
        (≤-trans (x⊓y≤x _ 1#) (maxᵗ-lub n 0≤δ (λ w w< →
          ≤-trans (≡-≤ (cost¹-cat c d Ea xa a u w (E v (π w)) (x (π w))))
            (⊔-lub (dP-≤ 0≤δ (λ i i< → proj₁ (f w w<) i i<))
                   (dP-≤ 0≤δ (λ i i< → proj₂ (f w w<) i i<)))))))
  st-complete (suc r) a u v {E} {x} {δ} u< 0≤δ (π , p , f) =
    ≤-trans (≡-≤ (G²-at a u (msgs c E (st r E x) v) u<))
      (≤-trans (match-≤σ n 1# (cost² c Ea idx a u) (msgs c E (st r E x) v) π p)
        (≤-trans (x⊓y≤x _ 1#) (maxᵗ-lub n 0≤δ (λ w w< →
          ≤-trans (≡-≤ (cost²-cat c Ea idx a u w (E v (π w)) (st r E x (π w))))
            (⊔-lub (dP-≤ 0≤δ (λ i i< → proj₁ (f w w<) i i<))
                   (st-complete r a w (π w) w< 0≤δ (proj₂ (f w w<))))))))

  st-sound : ∀ r a u v {E x δ} → u ℕ.< n → δ ≤ 1# → st r E x v (idx a u) < δ →
             WL~ n c d (suc r) δ (Ea a) E (xa a) x u v
  st-sound zero a u v {E} {x} {δ} u< δ≤1 s<δ = go (match-sound n 1# (cost¹ c d Ea xa a u) (msgs c E x v) δ≤1
                                                      (≡-< (G¹-at a u (msgs c E x v) u<) s<δ))
    where
    go : _ → _
    go (σ , pσ , ok) = σ , pσ , λ w w< →
      let lt = ≡-< (cost¹-cat c d Ea xa a u w (E v (σ w)) (x (σ w))) (ok w w<)
      in (λ i i< → <⇒≤ (≤-<-trans (dP-≥ c _ _ i i<) (≤-<-trans (x≤x⊔y _ _) lt)))
       , (λ i i< → <⇒≤ (≤-<-trans (dP-≥ d _ _ i i<) (≤-<-trans (y≤x⊔y _ _) lt)))
  st-sound (suc r) a u v {E} {x} {δ} u< δ≤1 s<δ = go (match-sound n 1# (cost² c Ea idx a u) (msgs c E (st r E x) v) δ≤1
                                                        (≡-< (G²-at a u (msgs c E (st r E x) v) u<) s<δ))
    where
    go : _ → _
    go (σ , pσ , ok) = σ , pσ , λ w w< →
      let lt = ≡-< (cost²-cat c Ea idx a u w (E v (σ w)) (st r E x (σ w))) (ok w w<)
      in (λ i i< → <⇒≤ (≤-<-trans (dP-≥ c _ _ i i<) (≤-<-trans (x≤x⊔y _ _) lt)))
       , st-sound r a w (σ w) w< δ≤1 (≤-<-trans (y≤x⊔y _ _) lt)
