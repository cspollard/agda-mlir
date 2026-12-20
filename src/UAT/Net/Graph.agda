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
--
-- Wide rounds (PLAN.md §4, "Set, graph and attention models", step 5):
-- a round has one deep set per output coordinate, each with its own K
-- and ρ; NN.Graph has one φ and one ρ for the whole round.
--
--   WideNet m k Dφ   one φ : Aᵐ → Aᴷ, one ρ : Aᴷ → Aᵏ (any depths)
--   ⟦ w ⟧ʷ N y       ρ (Σ_{w<N} φ (y w))
--   widen, toWideNet  the wide network for k deep sets nets 0 … nets (k − 1):
--                    φ = φ₀ ∥ … ∥ φ_{k−1}, ρ = the diag of the ρⱼ, each
--                    padded to the depth D̄ (padTo≤), emptyᵈ at the end
--   ⟦toWideNet⟧      coordinate j < k of the wide network is nets j
--   MPNNʷ, ⟦_⟧ʷᵍ     MPNNs with wide rounds; toWide g, with ⟦toWide⟧
--                    equal in meaning to g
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

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
import Data.Nat.Properties as ℕP

open IsOrderedHeytingField F hiding (zero)
open IsPseudoOrderedLattice L using (⊔-cong; ⊓-cong)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-cong)

open import UAT.Base F L using (Point; Tuple; IsPerm)
open import UAT.Net.Deep F L using (Deep; Affine; out; hid; ⟦_⟧ᵈ; ⟦⟧ᵈ-cong; maxᵈ; ⟦maxᵈ⟧; minᵈ; ⟦minᵈ⟧;
                                    constᵈ; ⟦constᵈ⟧; padTo; ⟦padTo⟧; _∥_; ⟦∥⟧; diag; ⟦diag⟧;
                                    padᵈ; ⟦padᵈ⟧)
open import UAT.Family using (pick; pick-<)
open import UAT.Series F L using (Σ-perm)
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

------------------------------------------------------------------------
-- Wide rounds

-- The network with no outputs, and padding to any greater depth.
emptyᵈ : ∀ {m} D → Deep m D 0
emptyᵈ zero    = out (record { W = λ _ _ → 0# ; b = λ _ → 0# })
emptyᵈ (suc D) = hid {k = 0} (record { W = λ _ _ → 0# ; b = λ _ → 0# }) (emptyᵈ D)

-- Padding a network to any greater depth (recursion on the proof, so no cast).
padTo≤ : ∀ {m D D̄} → D ℕ.≤ D̄ → Deep m D 1 → Deep m D̄ 1
padTo≤ {D̄ = D̄} z≤n      N         = padTo D̄ N
padTo≤ (s≤s le)         (hid A N) = hid A (padTo≤ le N)

⟦padTo≤⟧ : ∀ {m D D̄} (le : D ℕ.≤ D̄) (N : Deep m D 1) x → ⟦ padTo≤ le N ⟧ᵈ x 0 ≈ ⟦ N ⟧ᵈ x 0
⟦padTo≤⟧ {D̄ = D̄} z≤n      N         x = ⟦padTo⟧ D̄ N x
⟦padTo≤⟧ (s≤s le)         (hid A N) x = ⟦padTo≤⟧ le N _

-- One φ and one ρ for a whole round: k outputs.
record WideNet (m k Dφ : ℕ) : Set a where
  field
    K  : ℕ
    Dρ : ℕ
    φ  : Deep m Dφ K
    ρ  : Deep K Dρ k

⟦_⟧ʷ : ∀ {m k Dφ} → WideNet m k Dφ → ℕ → Tuple → Point
⟦ w ⟧ʷ N y = ⟦ ρ ⟧ᵈ (λ i → Σ[< N ] (λ v → ⟦ φ ⟧ᵈ (y v) i))
  where open WideNet w

-- Summing over the elements commutes with placing side by side.
private
  Σ-pick : ∀ n N (p q : ℕ → ℕ → A) k →
           (Σ[< N ] λ i → pick n (p i) (q i) k) ≈
           pick n (λ k → Σ[< N ] λ i → p i k) (λ k → Σ[< N ] λ i → q i k) k
  Σ-pick zero    N p q k       = refl
  Σ-pick (suc n) N p q zero    = refl
  Σ-pick (suc n) N p q (suc k) = Σ-pick n N (λ i j → p i (suc j)) q k

-- The sum over the elements of a pair of side-by-side networks.
Z-split : ∀ {m Dφ K₀ K₁} (φ₀ : Deep m Dφ K₀) (φ₁ : Deep m Dφ K₁) N (y : Tuple) i →
          (Σ[< N ] λ v → ⟦ φ₀ ∥ φ₁ ⟧ᵈ (y v) i)
          ≈ pick K₀ (λ i → Σ[< N ] λ v → ⟦ φ₀ ⟧ᵈ (y v) i) (λ i → Σ[< N ] λ v → ⟦ φ₁ ⟧ᵈ (y v) i) i
Z-split {K₀ = K₀} φ₀ φ₁ N y i =
  trans (Σ-cong N (λ v → ⟦∥⟧ φ₀ φ₁ (y v) i))
        (Σ-pick K₀ N (λ v → ⟦ φ₀ ⟧ᵈ (y v)) (λ v → ⟦ φ₁ ⟧ᵈ (y v)) i)

-- One step of the induction: φ₀ ∥ φ₁ and the diagonal of ρ₀ and R′.
wide-step : ∀ {m Dφ D K₀ K₁ k} (φ₀ : Deep m Dφ K₀) (φ₁ : Deep m Dφ K₁) (ρ₀ : Deep K₀ D 1)
            (R′ : Deep K₁ D k) N (y : Tuple) j →
            ⟦ diag ρ₀ R′ ⟧ᵈ (λ i → Σ[< N ] λ v → ⟦ φ₀ ∥ φ₁ ⟧ᵈ (y v) i) j
            ≈ pick 1 (⟦ ρ₀ ⟧ᵈ (λ i → Σ[< N ] λ v → ⟦ φ₀ ⟧ᵈ (y v) i))
                     (⟦ R′ ⟧ᵈ (λ i → Σ[< N ] λ v → ⟦ φ₁ ⟧ᵈ (y v) i)) j
wide-step φ₀ φ₁ ρ₀ R′ N y j =
  trans (⟦⟧ᵈ-cong (diag ρ₀ R′) (λ i _ → Z-split φ₀ φ₁ N y i) j) (⟦diag⟧ ρ₀ R′ _ _ j)

module _ (m Dφ : ℕ) where
  open SetNetᵈ using (K; Dρ; φ; ρ)

  -- The largest readout depth among the first k networks.
  maxDρ : ℕ → (ℕ → SetNetᵈ m Dφ) → ℕ
  maxDρ zero    nets = 0
  maxDρ (suc k) nets = Dρ (nets 0) ℕ.⊔ maxDρ k (λ j → nets (suc j))

  Bound : ℕ → ℕ → (ℕ → SetNetᵈ m Dφ) → Set
  Bound k D̄ nets = ∀ j → j ℕ.< k → Dρ (nets j) ℕ.≤ D̄

  bound-max : ∀ k (nets : ℕ → SetNetᵈ m Dφ) → Bound k (maxDρ k nets) nets
  bound-max (suc k) nets zero    _         = ℕP.m≤m⊔n _ _
  bound-max (suc k) nets (suc j) (s≤s j<k) =
    ℕP.≤-trans (bound-max k (λ i → nets (suc i)) j j<k) (ℕP.m≤n⊔m _ _)

  Bound-suc : ∀ k D̄ (nets : ℕ → SetNetᵈ m Dφ) → Bound (suc k) D̄ nets → Bound k D̄ (λ j → nets (suc j))
  Bound-suc k D̄ nets b j j<k = b (suc j) (s≤s j<k)

  -- The wide network: φ = φ₀ ∥ φ₁ ∥ … (emptyᵈ at the end), ρ = the diag of
  -- the ρⱼ padded to the depth D̄.  Its coordinate j < k is the j-th deep set.
  record Wide (k D̄ : ℕ) (nets : ℕ → SetNetᵈ m Dφ) : Set (a ⊔ˡ ℓ) where
    field
      K′  : ℕ
      φ′  : Deep m Dφ K′
      ρ′  : Deep K′ D̄ k
      sem : ∀ N (y : Tuple) j → j ℕ.< k →
            ⟦ ρ′ ⟧ᵈ (λ i → Σ[< N ] λ v → ⟦ φ′ ⟧ᵈ (y v) i) j ≈ ⟦ nets j ⟧ˢᵉᵗᵈ N y

  widen-suc : ∀ k D̄ (nets : ℕ → SetNetᵈ m Dφ) → Bound (suc k) D̄ nets →
              Wide k D̄ (λ j → nets (suc j)) → Wide (suc k) D̄ nets
  widen-suc k D̄ nets b W =
    record { K′ = K (nets 0) ℕ.+ K′ ; φ′ = φ (nets 0) ∥ φ′ ; ρ′ = diag ρ₀ ρ′ ; sem = sem′ }
    where
    open Wide W
    ρ₀ = padTo≤ (b 0 (s≤s z≤n)) (ρ (nets 0))
    sem′ : ∀ N (y : Tuple) j → j ℕ.< suc k →
           ⟦ diag ρ₀ ρ′ ⟧ᵈ (λ i → Σ[< N ] λ v → ⟦ φ (nets 0) ∥ φ′ ⟧ᵈ (y v) i) j ≈ ⟦ nets j ⟧ˢᵉᵗᵈ N y
    sem′ N y zero    _          =
      trans (wide-step (φ (nets 0)) φ′ ρ₀ ρ′ N y 0)
            (⟦padTo≤⟧ (b 0 (s≤s z≤n)) (ρ (nets 0)) _)
    sem′ N y (suc j) (s≤s j<k) = trans (wide-step (φ (nets 0)) φ′ ρ₀ ρ′ N y (suc j)) (sem N y j j<k)

  widen : ∀ k D̄ (nets : ℕ → SetNetᵈ m Dφ) → Bound k D̄ nets → Wide k D̄ nets
  widen zero    D̄ nets b = record { K′ = 0 ; φ′ = emptyᵈ Dφ ; ρ′ = emptyᵈ D̄ ; sem = λ N y j () }
  widen (suc k) D̄ nets b = widen-suc k D̄ nets b (widen k D̄ (λ j → nets (suc j)) (Bound-suc k D̄ nets b))

  asWide : ∀ {k D̄ nets} → Wide k D̄ nets → WideNet m k Dφ
  asWide {D̄ = D̄} W = record { K = K′ ; Dρ = D̄ ; φ = φ′ ; ρ = ρ′ } where open Wide W

  ⟦asWide⟧ : ∀ {k D̄ nets} (W : Wide k D̄ nets) N (y : Tuple) j → j ℕ.< k →
             ⟦ asWide W ⟧ʷ N y j ≈ ⟦ nets j ⟧ˢᵉᵗᵈ N y
  ⟦asWide⟧ W = Wide.sem W

  toWideNet : ∀ k D̄ (nets : ℕ → SetNetᵈ m Dφ) → Bound k D̄ nets → WideNet m k Dφ
  toWideNet k D̄ nets b = asWide {k} {D̄} {nets} (widen k D̄ nets b)

  ⟦toWideNet⟧ : ∀ k D̄ (nets : ℕ → SetNetᵈ m Dφ) (b : Bound k D̄ nets) N (y : Tuple) j → j ℕ.< k →
                ⟦ toWideNet k D̄ nets b ⟧ʷ N y j ≈ ⟦ nets j ⟧ˢᵉᵗᵈ N y
  ⟦toWideNet⟧ k D̄ nets b = ⟦asWide⟧ {k} {D̄} {nets} (widen k D̄ nets b)

------------------------------------------------------------------------
-- MPNNs with wide rounds

data MPNNʷ (c : ℕ) : ℕ → Set a where
  readoutʷ : ∀ {d Dφ} → SetNetᵈ d Dφ → MPNNʷ c d
  roundʷ   : ∀ {d} k {Dφ} → WideNet (c ℕ.+ d) k Dφ → MPNNʷ c k → MPNNʷ c d

stepʷ : ∀ c {d k Dφ} → WideNet (c ℕ.+ d) k Dφ → ℕ → Edges → Tuple → Tuple
stepʷ c w n E h v = ⟦ w ⟧ʷ n (msgs c E h v)

⟦_⟧ʷᵍ : ∀ {c d} → MPNNʷ c d → ℕ → Edges → Tuple → A
⟦ readoutʷ net    ⟧ʷᵍ n E h = ⟦ net ⟧ˢᵉᵗᵈ n h
⟦_⟧ʷᵍ {c} (roundʷ k w g) n E h = ⟦ g ⟧ʷᵍ n E (stepʷ c w n E h)

toWide : ∀ {c d} → MPNN c d → MPNNʷ c d
toWide (readout net)            = readoutʷ net
toWide {c} {d} (round k {Dφ} nets g) =
  roundʷ k (toWideNet (c ℕ.+ d) Dφ k (maxDρ (c ℕ.+ d) Dφ k nets) nets (bound-max (c ℕ.+ d) Dφ k nets)) (toWide g)

⟦toWide⟧ : ∀ {c d} (g : MPNN c d) n E h → ⟦ toWide g ⟧ʷᵍ n E h ≈ ⟦ g ⟧ᵍ n E h
⟦toWide⟧ (readout net) n E h = refl
⟦toWide⟧ {c} {d} (round k {Dφ} nets g) n E h =
  trans (⟦toWide⟧ g n E (stepʷ c w n E h))
        (⟦⟧ᵍ-cong g n E (λ v _ j j<k →
           ⟦toWideNet⟧ (c ℕ.+ d) Dφ k (maxDρ (c ℕ.+ d) Dφ k nets) nets (bound-max (c ℕ.+ d) Dφ k nets) n (msgs c E h v) j j<k))
  where w = toWideNet (c ℕ.+ d) Dφ k (maxDρ (c ℕ.+ d) Dφ k nets) nets (bound-max (c ℕ.+ d) Dφ k nets)

------------------------------------------------------------------------
-- Wide rounds: congruence and invariance

⟦⟧ʷ-cong : ∀ {m k Dφ} (w : WideNet m k Dφ) N {x y} → x ≋ᵀ[ N , m ] y → ∀ j → ⟦ w ⟧ʷ N x j ≈ ⟦ w ⟧ʷ N y j
⟦⟧ʷ-cong w N x≈ j = ⟦⟧ᵈ-cong ρ (λ i _ → Σ-cong< N (λ v v< → ⟦⟧ᵈ-cong φ (x≈ v v<) i)) j
  where open WideNet w

stepʷ-cong : ∀ c {d k Dφ} (w : WideNet (c ℕ.+ d) k Dφ) n E {h h′} →
             h ≋ᵀ[ n , d ] h′ → ∀ v j → stepʷ c w n E h v j ≈ stepʷ c w n E h′ v j
stepʷ-cong c w n E h≈ v j = ⟦⟧ʷ-cong w n (λ u u< → cat-≋ c (λ _ _ → refl) (h≈ u u<)) j

⟦⟧ʷᵍ-cong : ∀ {c d} (g : MPNNʷ c d) n E {h h′} → h ≋ᵀ[ n , d ] h′ → ⟦ g ⟧ʷᵍ n E h ≈ ⟦ g ⟧ʷᵍ n E h′
⟦⟧ʷᵍ-cong (readoutʷ net) n E h≈ = ⟦⟧ˢᵉᵗᵈ-cong net n h≈
⟦⟧ʷᵍ-cong {c} (roundʷ k w g) n E h≈ = ⟦⟧ʷᵍ-cong g n E (λ v _ j _ → stepʷ-cong c w n E h≈ v j)

-- One wide round commutes with relabelling: the sum over the elements
-- does not see a permutation of them.
stepʷ-relabel : ∀ c {d k Dφ} (w : WideNet (c ℕ.+ d) k Dφ) n {π} → IsPerm n π → ∀ E h v j →
                stepʷ c w n (relabelᴱ π E) (relabelᵀ π h) v j ≈ stepʷ c w n E h (π v) j
stepʷ-relabel c w n {π} p E h v j =
  ⟦⟧ᵈ-cong ρ (λ i _ → Σ-perm p (λ u → ⟦ φ ⟧ᵈ (msgs c E h (π v) u) i)) j
  where open WideNet w

⟦⟧ʷᵍ-relabel : ∀ {c d} (g : MPNNʷ c d) n {π} → IsPerm n π → ∀ E h →
               ⟦ g ⟧ʷᵍ n (relabelᴱ π E) (relabelᵀ π h) ≈ ⟦ g ⟧ʷᵍ n E h
⟦⟧ʷᵍ-relabel (readoutʷ net) n {π} p E h = ⟦⟧ˢᵉᵗᵈ-symmetric net n π p h
⟦⟧ʷᵍ-relabel {c} (roundʷ k w g) n {π} p E h =
  trans (⟦⟧ʷᵍ-cong g n (relabelᴱ π E) (λ v _ j _ → stepʷ-relabel c w n p E h v j))
        (⟦⟧ʷᵍ-relabel g n p E (stepʷ c w n E h))

⟦⟧ʷᵍ-invariant : ∀ {c d} (g : MPNNʷ c d) n → Invariant n (⟦ g ⟧ʷᵍ n)
⟦⟧ʷᵍ-invariant g n π p E x = ⟦⟧ʷᵍ-relabel g n p E x
