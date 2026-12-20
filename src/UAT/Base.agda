{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Universal approximation: the setting shared by every theorem of the
-- UAT hierarchy (plan: UAT.md).
--
-- Over an ordered Heyting field with a pseudo-ordered lattice (agda-
-- reals' Data.Real.Abstract, as for its continuity and derivatives),
-- with errors written 1/[1+ n ] so that a modulus is a function ℕ → ℕ:
--
--   Point                   a point of Aᵈ, as a family ℕ → A of which
--                           the coordinates i < d count (so the
--                           finite sums Σ[< n ] of agda-reals'
--                           Series.Base apply, with their lemmas)
--   x ∈ᴮ[ l , u ]           x lies in the box Πᵢ [ l i , u i ]
--   Close d δ x y           ∣ x i - y i ∣ ≤ δ for every i < d (ℓ∞)
--   IsUniformlyContinuousᴮ  a modulus ω with Close d 1/[1+ ω n ] x y →
--                           ∣ f x - f y ∣ ≤ 1/[1+ n ] on the box (at
--                           d = 1, agda-reals' IsUniformlyContinuous)
--   Within d n l u f g      ∣ f x - g x ∣ ≤ 1/[1+ n ] on the box
--   Universal d … Target    every target is approximated to every
--                           1/[1+ n ] by some network
--   listPt xs               the list xs as a point (0# past its end)
--   Symmetric N f           f takes the same value at any two orderings
--                           of a list of N elements (stdlib's _↭_)
--
-- Tuples of points, for sets of elements of Aᵈ (phase 4, step 5):
--
--   Tuple                   N points of Aᵈ, as a family ℕ → Point
--   x ∈ᵀ[ l , u ]           every x i (i < N) lies in the box
--   IsUniformlyContinuousᵀ  a modulus ω with x i, y i within 1/[1+ ω n ]
--                           (ℓ∞, for every i < N) → ∣ f x - f y ∣ ≤ 1/[1+ n ]
--   IsPerm N σ              σ permutes [N]: an inverse on [N]
--   Symmetricᵀ N f          f (x ∘ σ) ≈ f x for every permutation σ of [N]
--
-- Imports only the standard library and agda-reals, so that UAT can
-- leave this repository (UAT.md, "Spinning off"); UAT.Link.* is the
-- only part that sees the compiler.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Base
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base using (ℕ; zero; suc) renaming (_<_ to _<ℕ_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F using (_≤_; _-_)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])

------------------------------------------------------------------------
-- Points, boxes, distances

Point : Set a
Point = ℕ → A

-- x lies in the box Πᵢ<d [ l i , u i ].
infix 4 _∈ᴮ[_,_]
_∈ᴮ[_,_] : {d : ℕ} → Point → Point → Point → Set ℓ₃
_∈ᴮ[_,_] {d} x l u = ∀ i → i <ℕ d → x i ∈[ l i , u i ]

Close : (d : ℕ) → A → Point → Point → Set _
Close d δ x y = ∀ i → i <ℕ d → ∣ x i - y i ∣ ≤ δ

------------------------------------------------------------------------
-- Targets

record IsUniformlyContinuousᴮ (d : ℕ) (l u : Point) (f : Point → A) : Set (a ⊔ˡ ℓ₃) where
  field
    ω   : ℕ → ℕ
    est : ∀ n x y → _∈ᴮ[_,_] {d} x l u → _∈ᴮ[_,_] {d} y l u →
          Close d 1/[1+ ω n ] x y → ∣ f x - f y ∣ ≤ 1/[1+ n ]

------------------------------------------------------------------------
-- Approximation

Within : (d n : ℕ) (l u : Point) → (Point → A) → (Point → A) → Set _
Within d n l u f g = ∀ x → _∈ᴮ[_,_] {d} x l u → ∣ f x - g x ∣ ≤ 1/[1+ n ]

-- A class of networks, given by their semantics, is universal for a
-- class of targets on the box when it approximates each target to
-- every precision.  Constructive: the network is computed from n and
-- the target's evidence (e.g. its modulus), which is what gives the
-- quantitative bounds.
Universal : ∀ {n′ t} (d : ℕ) (Net : Set n′) (⟦_⟧ : Net → Point → A)
            (l u : Point) (Target : (Point → A) → Set t) → Set _
Universal d Net ⟦_⟧ l u Target =
  ∀ f → Target f → ∀ n → Σ[ N ∈ Net ] Within d n l u f ⟦ N ⟧

------------------------------------------------------------------------
-- Symmetric targets

listPt : List A → Point
listPt []       _       = 0#
listPt (x ∷ xs) zero    = x
listPt (x ∷ xs) (suc i) = listPt xs i

-- f does not see the order of its first N coordinates.
Symmetric : ℕ → (Point → A) → Set _
Symmetric N f = ∀ xs ys → length xs ≡ N → xs ↭ ys → f (listPt xs) ≈ f (listPt ys)

------------------------------------------------------------------------
-- Tuples of points

Tuple : Set a
Tuple = ℕ → Point

infix 4 _∈ᵀ[_,_]
_∈ᵀ[_,_] : {N d : ℕ} → Tuple → Point → Point → Set ℓ₃
_∈ᵀ[_,_] {N} {d} x l u = ∀ i → i <ℕ N → _∈ᴮ[_,_] {d} (x i) l u

Closeᵀ : (N d : ℕ) → A → Tuple → Tuple → Set _
Closeᵀ N d δ x y = ∀ i → i <ℕ N → Close d δ (x i) (y i)

record IsUniformlyContinuousᵀ (N d : ℕ) (l u : Point) (f : Tuple → A) : Set (a ⊔ˡ ℓ₃) where
  field
    ω   : ℕ → ℕ
    est : ∀ n x y → _∈ᵀ[_,_] {N} {d} x l u → _∈ᵀ[_,_] {N} {d} y l u →
          Closeᵀ N d 1/[1+ ω n ] x y → ∣ f x - f y ∣ ≤ 1/[1+ n ]

-- σ permutes [N] = {0, …, N − 1}, with inverse inv.
record IsPerm (N : ℕ) (σ : ℕ → ℕ) : Set where
  field
    inv     : ℕ → ℕ
    maps    : ∀ i → i <ℕ N → σ i <ℕ N
    inv-maps : ∀ j → j <ℕ N → inv j <ℕ N
    σ∘inv   : ∀ j → j <ℕ N → σ (inv j) ≡ j
    inv∘σ   : ∀ i → i <ℕ N → inv (σ i) ≡ i

-- f does not see the order of its N elements.
Symmetricᵀ : ℕ → (Tuple → A) → Set _
Symmetricᵀ N f = ∀ σ → IsPerm N σ → ∀ x → f (λ i → x (σ i)) ≈ f x
