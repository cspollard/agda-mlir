{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Message-passing networks (UAT.md, phase 5, step 3), as mathematical
-- objects.
--
-- A round updates every node v at once: coordinate j of v's new state
-- is a deep set over the messages cat c (E v w) (h w), w < n, so that
-- each coordinate has its own φ and ρ (a wide deep set, as one network
-- for all j).  The readout is a deep set over the final node states.
--
--   clampˢ lo hi net   net's output clamped to [lo, hi] (two more ReLU
--                      layers after ρ: (y ⊔ lo) ⊓ hi)
--   MPNN c d           a network on states in Aᵈ with edge features in
--                      Aᶜ: readout net, or round k nets g (new states in
--                      Aᵏ, then g)
--   msgs c E h v       the elements node v aggregates over
--   step c nets n E h  one round on n nodes
--   ⟦ g ⟧ᵍ n E x       the network on the graph (E, x)
--   rounds g           its number of rounds
--   ⟦⟧ᵍ-cong           congruence in the node states
--   ⟦⟧ᵍ-invariant      every MPNN is invariant under relabelling the
--                      nodes (UAT.Graph.Base.Invariant), by construction:
--                      each deep set is symmetric (⟦⟧ˢᵉᵗᵈ-symmetric)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Net.Graph
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)

open IsOrderedHeytingField F hiding (zero)
open IsPseudoOrderedLattice L using (⊔-cong; ⊓-cong)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<)

open import UAT.Base F L using (Point; Tuple; IsPerm)
open import UAT.Net.Deep F L using (Deep; ⟦_⟧ᵈ; ⟦⟧ᵈ-cong; maxᵈ; ⟦maxᵈ⟧; minᵈ; ⟦minᵈ⟧;
                                    constᵈ; ⟦constᵈ⟧; padTo; ⟦padTo⟧)
open import UAT.Net.Set F L using (SetNetᵈ; ⟦_⟧ˢᵉᵗᵈ; ⟦⟧ˢᵉᵗᵈ-symmetric)
open import UAT.Graph.Base F L using (Edges; cat; cat-≋; relabelᴱ; relabelᵀ; Invariant)

------------------------------------------------------------------------
-- Deep sets: congruence, clamping

-- Tuples equal on the first N elements, first d coordinates.
_≋ᵀ[_,_]_ : Tuple → ℕ → ℕ → Tuple → Set _
x ≋ᵀ[ N , d ] y = ∀ i → i ℕ.< N → ∀ k → k ℕ.< d → x i k ≈ y i k

⟦⟧ˢᵉᵗᵈ-cong : ∀ {d Dφ} (net : SetNetᵈ d Dφ) N {x y} → x ≋ᵀ[ N , d ] y →
              ⟦ net ⟧ˢᵉᵗᵈ N x ≈ ⟦ net ⟧ˢᵉᵗᵈ N y
⟦⟧ˢᵉᵗᵈ-cong net N x≈ = ⟦⟧ᵈ-cong ρ (λ k _ → Σ-cong< N (λ i i< → ⟦⟧ᵈ-cong φ (x≈ i i<) k)) 0
  where open SetNetᵈ net

clampˢ : ∀ {d Dφ} → A → A → SetNetᵈ d Dφ → SetNetᵈ d Dφ
clampˢ lo hi net = record
  { K  = K
  ; Dρ = suc (suc Dρ)
  ; φ  = φ
  ; ρ  = minᵈ (maxᵈ ρ (padTo Dρ (constᵈ lo))) (padTo (suc Dρ) (constᵈ hi))
  }
  where open SetNetᵈ net

⟦clampˢ⟧ : ∀ {d Dφ} lo hi (net : SetNetᵈ d Dφ) N x →
           ⟦ clampˢ lo hi net ⟧ˢᵉᵗᵈ N x ≈ ((⟦ net ⟧ˢᵉᵗᵈ N x ⊔ lo) ⊓ hi)
⟦clampˢ⟧ lo hi net N x =
  trans (⟦minᵈ⟧ (maxᵈ ρ (padTo Dρ (constᵈ lo))) (padTo (suc Dρ) (constᵈ {K} hi)) Z)
        (⊓-cong (trans (⟦maxᵈ⟧ ρ (padTo Dρ (constᵈ lo)) Z)
                       (⊔-cong refl (trans (⟦padTo⟧ Dρ (constᵈ {K} lo) Z) (⟦constᵈ⟧ {K} lo Z))))
                (trans (⟦padTo⟧ (suc Dρ) (constᵈ {K} hi) Z) (⟦constᵈ⟧ {K} hi Z)))
  where
  open SetNetᵈ net
  Z : Point
  Z k = Σ[< N ] (λ i → ⟦ φ ⟧ᵈ (x i) k)

------------------------------------------------------------------------
-- Networks

data MPNN (c : ℕ) : ℕ → Set a where
  readout : ∀ {d Dφ} → SetNetᵈ d Dφ → MPNN c d
  round   : ∀ {d} k {Dφ} → (ℕ → SetNetᵈ (c ℕ.+ d) Dφ) → MPNN c k → MPNN c d

msgs : ℕ → Edges → Tuple → ℕ → Tuple
msgs c E h v w = cat c (E v w) (h w)

step : ∀ c {d Dφ} → (ℕ → SetNetᵈ (c ℕ.+ d) Dφ) → ℕ → Edges → Tuple → Tuple
step c nets n E h v j = ⟦ nets j ⟧ˢᵉᵗᵈ n (msgs c E h v)

⟦_⟧ᵍ : ∀ {c d} → MPNN c d → ℕ → Edges → Tuple → A
⟦ readout net    ⟧ᵍ n E h = ⟦ net ⟧ˢᵉᵗᵈ n h
⟦_⟧ᵍ {c} (round k nets g) n E h = ⟦ g ⟧ᵍ n E (step c nets n E h)

rounds : ∀ {c d} → MPNN c d → ℕ
rounds (readout _)    = zero
rounds (round _ _ g) = suc (rounds g)

------------------------------------------------------------------------
-- Congruence

step-cong : ∀ c {d Dφ} (nets : ℕ → SetNetᵈ (c ℕ.+ d) Dφ) n E {h h′} →
            h ≋ᵀ[ n , d ] h′ → ∀ v j → step c nets n E h v j ≈ step c nets n E h′ v j
step-cong c nets n E h≈ v j =
  ⟦⟧ˢᵉᵗᵈ-cong (nets j) n (λ w w< → cat-≋ c (λ _ _ → refl) (h≈ w w<))

⟦⟧ᵍ-cong : ∀ {c d} (g : MPNN c d) n E {h h′} → h ≋ᵀ[ n , d ] h′ → ⟦ g ⟧ᵍ n E h ≈ ⟦ g ⟧ᵍ n E h′
⟦⟧ᵍ-cong (readout net)    n E h≈ = ⟦⟧ˢᵉᵗᵈ-cong net n h≈
⟦⟧ᵍ-cong {c} (round k nets g) n E h≈ = ⟦⟧ᵍ-cong g n E (λ v _ j _ → step-cong c nets n E h≈ v j)

------------------------------------------------------------------------
-- Invariance

-- One round commutes with relabelling.
step-relabel : ∀ c {d Dφ} (nets : ℕ → SetNetᵈ (c ℕ.+ d) Dφ) n {π} → IsPerm n π → ∀ E h v j →
               step c nets n (relabelᴱ π E) (relabelᵀ π h) v j ≈ step c nets n E h (π v) j
step-relabel c nets n {π} p E h v j = ⟦⟧ˢᵉᵗᵈ-symmetric (nets j) n π p (msgs c E h (π v))

⟦⟧ᵍ-relabel : ∀ {c d} (g : MPNN c d) n {π} → IsPerm n π → ∀ E h →
              ⟦ g ⟧ᵍ n (relabelᴱ π E) (relabelᵀ π h) ≈ ⟦ g ⟧ᵍ n E h
⟦⟧ᵍ-relabel (readout net) n {π} p E h = ⟦⟧ˢᵉᵗᵈ-symmetric net n π p h
⟦⟧ᵍ-relabel {c} (round k nets g) n {π} p E h =
  trans (⟦⟧ᵍ-cong g n (relabelᴱ π E) (λ v _ j _ → step-relabel c nets n p E h v j))
        (⟦⟧ᵍ-relabel g n p E (step c nets n E h))

⟦⟧ᵍ-invariant : ∀ {c d} (g : MPNN c d) n → Invariant n (⟦ g ⟧ᵍ n)
⟦⟧ᵍ-invariant g n π p E x = ⟦⟧ᵍ-relabel g n p E x
