{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Graphs with real features (UAT.md, phase 5, step 1).
--
-- A graph on n nodes is a family of edge features E v w ∈ Aᶜ (v, w < n)
-- and node features x v ∈ Aᵈ.  The plain graph is one instance: c = 2,
-- E v w = (adjacency, [v ≡ w]); then a sum over all w of a function of
-- (E v w, h w) is a sum over the neighbours, a sum over all nodes and a
-- self term, which is how the adjacency enters as a matmul.
--
--   Edges                    E : ℕ → ℕ → Point
--   cat c e h                the point (e 0, …, e (c − 1), h 0, h 1, …):
--                            an edge feature next to a node state
--   cat-ind                  a pointwise property of the parts holds
--                            for cat (instances: cat∈, cat-close, cat-≋)
--   _∈ᴱ[_,_]                 every E v w (v, w < n) lies in the box
--   relabelᴱ π E, relabelᵀ   the graph with its nodes renamed by π
--   Invariant n c d F        F (relabelᴱ π E) (relabelᵀ π x) ≈ F E x for
--                            every permutation π of [n]
--   IsUniformlyContinuousᵀᵛ  a map from N-tuples to Aᵏ, uniformly
--                            continuous in ℓ∞ with one modulus for all
--                            k outputs (the update of one round)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Graph.Base
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F using (_≤_; _-_)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

open import UAT.Base F L using (Point; _∈ᴮ[_,_]; Close; Tuple; _∈ᵀ[_,_]; Closeᵀ; IsPerm)

------------------------------------------------------------------------
-- Edge features next to node states

Edges : Set a
Edges = ℕ → ℕ → Point

cat : ℕ → Point → Point → Point
cat zero    e h i       = h i
cat (suc c) e h zero    = e zero
cat (suc c) e h (suc i) = cat c (λ j → e (suc j)) h i

-- A property of three families, holding coordinatewise on the parts,
-- holds coordinatewise on cat.
cat-ind : ∀ {p} (P : A → A → A → Set p) c {d e e′ e″ h h′ h″} →
          (∀ i → i ℕ.< c → P (e i) (e′ i) (e″ i)) →
          (∀ i → i ℕ.< d → P (h i) (h′ i) (h″ i)) →
          ∀ i → i ℕ.< c ℕ.+ d → P (cat c e h i) (cat c e′ h′ i) (cat c e″ h″ i)
cat-ind P zero    pe ph i       i<       = ph i i<
cat-ind P (suc c) pe ph zero    _        = pe zero (s≤s z≤n)
cat-ind P (suc c) pe ph (suc i) (s≤s i<) = cat-ind P c (λ j j< → pe (suc j) (s≤s j<)) ph i i<

open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])

cat∈ : ∀ c {d e h le ue lh uh} →
       _∈ᴮ[_,_] {c} e le ue → _∈ᴮ[_,_] {d} h lh uh →
       _∈ᴮ[_,_] {c ℕ.+ d} (cat c e h) (cat c le lh) (cat c ue uh)
cat∈ c e∈ h∈ = cat-ind (λ x l u → x ∈[ l , u ]) c e∈ h∈

cat-close : ∀ c {d δ e e′ h h′} → Close c δ e e′ → Close d δ h h′ →
            Close (c ℕ.+ d) δ (cat c e h) (cat c e′ h′)
cat-close c {δ = δ} {h = h} ce ch =
  cat-ind (λ x y _ → ∣ x - y ∣ ≤ δ) c {e″ = λ _ → δ} {h″ = h} ce ch

cat-≋ : ∀ c {d e e′ h h′} → (∀ i → i ℕ.< c → e i ≈ e′ i) → (∀ i → i ℕ.< d → h i ≈ h′ i) →
        ∀ i → i ℕ.< c ℕ.+ d → cat c e h i ≈ cat c e′ h′ i
cat-≋ c {h = h} ee eh = cat-ind (λ x y _ → x ≈ y) c {e″ = λ _ → 0#} {h″ = h} ee eh

------------------------------------------------------------------------
-- Graphs in a box, relabelling, invariance

infix 4 _∈ᴱ[_,_]
_∈ᴱ[_,_] : {n c : ℕ} → Edges → Point → Point → Set ℓ₃
_∈ᴱ[_,_] {n} {c} E l u = ∀ v w → v ℕ.< n → w ℕ.< n → _∈ᴮ[_,_] {c} (E v w) l u

relabelᴱ : (ℕ → ℕ) → Edges → Edges
relabelᴱ π E v w = E (π v) (π w)

relabelᵀ : (ℕ → ℕ) → Tuple → Tuple
relabelᵀ π x v = x (π v)

Invariant : (n : ℕ) → (Edges → Tuple → A) → Set _
Invariant n G = ∀ π → IsPerm n π → ∀ E x → G (relabelᴱ π E) (relabelᵀ π x) ≈ G E x

------------------------------------------------------------------------
-- Maps to Aᵏ, uniformly continuous on N-tuples

record IsUniformlyContinuousᵀᵛ (N d k : ℕ) (l u : Point) (G : Tuple → Point) : Set (a ⊔ˡ ℓ₃) where
  field
    ω   : ℕ → ℕ
    est : ∀ n x y → _∈ᵀ[_,_] {N} {d} x l u → _∈ᵀ[_,_] {N} {d} y l u →
          Closeᵀ N d 1/[1+ ω n ] x y → Close k 1/[1+ n ] (G x) (G y)
