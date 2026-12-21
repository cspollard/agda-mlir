{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The WL converse, unconditionally (UAT.md, phase 8).
--
--   layout n N    the layout idx a u = a * n + u, with dec by division
--   net           for boxes lE ≤ uE and l ≤ u, a Net of every
--                 mesh 1/[1+ k ]: the reference graph a has edge
--                 feature (v, w, i) the grid point of digit
--                 (v * n + w) * c + i of (a mod P) and node feature
--                 (v, i) the grid point of digit v * d + i of (a div P),
--                 P = suc Kc ^ (n * n * c); the cover chooses a cell for
--                 every coordinate (UAT.Graph.GridArr)
--   wl-converse   WL-Converse for every R: R = 0 is converse-0 (with
--                 the graph that is lE everywhere) and R = suc R′ is
--                 converse-net with these nets
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Graph.GridNet
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
open import Data.Product.Base using (_,_; proj₁; proj₂; _×_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣x-y∣≈∣y-x∣)
open import Data.Real.Abstract.Derivative.Base F L using (mk∈; _∈[_,_])
open import Relation.Nullary.Negation using (¬_)
open import Data.Product.Base using (Σ-syntax)
open import UAT.Base F L using (Point; _∈ᵀ[_,_])
open import UAT.Graph.Digits
open import UAT.Graph.Ref F L using (Layout)
open import UAT.Graph.GridArr F L using (module Arr)
open import UAT.Graph.Converse F L using (WL-Converse; converse-0)
open import UAT.Graph.ConverseNet F L using (Net; Near; converse-net)
open import UAT.Graph.Base F L using (_∈ᴱ[_,_])

layout : ∀ n N → Layout n
layout n N = record
  { N = N ; dim = N ℕ.* n ; idx = λ a u → a ℕ.* n ℕ.+ u ; dec = dmz n
  ; dec-idx = λ a u u<n → dmz-at n a u u<n
  ; idx-lt  = λ a u a<N u<n → idx-< a N n u a<N u<n
  ; dec-lt  = dmz-lt n N }

net : IsArchimedean → ∀ c n d lE uE l u →
      (∀ i → i ℕ.< c → lE i ≤ uE i) → (∀ i → i ℕ.< d → l i ≤ u i) →
      ∀ k → Net c n d lE uE l u 1/[1+ k ]
net arch c n d lE uE l u lEuE lu k = record
  { Ly    = layout n NN
  ; Ea    = Ea
  ; xa    = xa
  ; Ea∈   = λ a _ v w _ _ i i< → AE.ref∈ i (dig KE (proj₂ (dmz P a)) ((v ℕ.* n ℕ.+ w) ℕ.* c ℕ.+ i)) i<
  ; xa∈   = λ a _ v _ i i< → AX.ref∈ i (dig KX (proj₁ (dmz P a)) (v ℕ.* d ℕ.+ i)) i<
  ; cover = cover
  }
  where
  module AE = Arr arch c k lE uE lEuE
  module AX = Arr arch d k l u lu
  KE = AE.Kc
  KX = AX.Kc
  P  = suc KE ^ ((n ℕ.* n) ℕ.* c)
  Q  = suc KX ^ (n ℕ.* d)
  NN = Q ℕ.* P

  Ea : ℕ → ℕ → ℕ → Point
  Ea a v w i = AE.ref i (dig KE (proj₂ (dmz P a)) ((v ℕ.* n ℕ.+ w) ℕ.* c ℕ.+ i))

  xa : ℕ → ℕ → Point
  xa a v i = AX.ref i (dig KX (proj₁ (dmz P a)) (v ℕ.* d ℕ.+ i))

  cover : ∀ E x → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᵀ[_,_] {n} {d} x l u →
          ¬ ¬ (Σ[ a ∈ ℕ ] (a ℕ.< NN × Near c n d lE uE l u 1/[1+ k ] (Ea a) (xa a) E x))
  cover E x E∈ x∈ ¬c =
    AE.arr (n ℕ.* n) fE fE∈ (λ { (aE , aE< , cE) →
    AX.arr n x (λ r i r< i< → x∈ r r< i i<) (λ { (aX , aX< , cX) →
      ¬c (aX ℕ.* P ℕ.+ aE , idx-< aX Q P aE aX< aE< ,
          near aE aX aE< cE cX) }) })
    where
    fE : ℕ → ℕ → A
    fE p i = E (proj₁ (dmz n p)) (proj₂ (dmz n p)) i

    fE∈ : ∀ p i → p ℕ.< n ℕ.* n → i ℕ.< c → fE p i ∈[ lE i , uE i ]
    fE∈ p i p< i< = E∈ _ _ (proj₁ q) (proj₂ q) i i<
      where q = dmz-lt n n p p<

    near : ∀ aE aX → aE ℕ.< P →
           (∀ r i → r ℕ.< n ℕ.* n → i ℕ.< c →
              ∣ fE r i - AE.ref i (dig KE aE (r ℕ.* c ℕ.+ i)) ∣ ≤ 1/[1+ k ]) →
           (∀ r i → r ℕ.< n → i ℕ.< d →
              ∣ x r i - AX.ref i (dig KX aX (r ℕ.* d ℕ.+ i)) ∣ ≤ 1/[1+ k ]) →
           Near c n d lE uE l u 1/[1+ k ] (Ea (aX ℕ.* P ℕ.+ aE)) (xa (aX ℕ.* P ℕ.+ aE)) E x
    near aE aX aE< cE cX = ne , nx
      where
      eq : dmz P (aX ℕ.* P ℕ.+ aE) ≡ (aX , aE)
      eq = dmz-at P aX aE aE<

      ne : ∀ v w → v ℕ.< n → w ℕ.< n →
           ∀ i → i ℕ.< c → ∣ Ea (aX ℕ.* P ℕ.+ aE) v w i - E v w i ∣ ≤ 1/[1+ k ]
      ne v w v< w< i i< =
        ≡.subst (λ p → ∣ AE.ref i (dig KE (proj₂ p) ((v ℕ.* n ℕ.+ w) ℕ.* c ℕ.+ i)) - E v w i ∣ ≤ 1/[1+ k ])
                (≡.sym eq)
          (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ _ _)
            (≡.subst (λ p → ∣ E (proj₁ p) (proj₂ p) i - AE.ref i (dig KE aE ((v ℕ.* n ℕ.+ w) ℕ.* c ℕ.+ i)) ∣ ≤ 1/[1+ k ])
                     (dmz-at n v w w<)
                     (cE (v ℕ.* n ℕ.+ w) i (idx-< v n n w v< w<) i<)))

      nx : ∀ v → v ℕ.< n → ∀ i → i ℕ.< d → ∣ xa (aX ℕ.* P ℕ.+ aE) v i - x v i ∣ ≤ 1/[1+ k ]
      nx v v< i i< =
        ≡.subst (λ p → ∣ AX.ref i (dig KX (proj₁ p) (v ℕ.* d ℕ.+ i)) - x v i ∣ ≤ 1/[1+ k ])
                (≡.sym eq)
          (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ _ _) (cX v i v< i<))

wl-converse : IsArchimedean → ∀ c n lE uE d l u →
              (∀ i → i ℕ.< c → lE i ≤ uE i) → (∀ i → i ℕ.< d → l i ≤ u i) →
              ∀ R → WL-Converse c n lE uE d l u R
wl-converse arch c n lE uE d l u lEuE lu zero =
  converse-0 arch c n lE uE d l u lu (λ _ _ → lE) (λ v w _ _ i i< → mk∈ ≤-refl (lEuE i i<))
wl-converse arch c n lE uE d l u lEuE lu (suc R′) =
  converse-net c n d lE uE l u arch (net arch c n d lE uE l u lEuE lu) R′
