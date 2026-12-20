{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Colour refinement (1-WL) on graphs with real features (UAT.md,
-- phase 5, step 2), and the expressivity bound: message passing does
-- not separate what refinement does not.
--
-- Refinement is a relation, not a hash: node v of (E, h) and node v′ of
-- (E′, h′) agree after r + 1 rounds when they agree after r and some
-- bijection π of the nodes matches every w with π w, with equal edge
-- features E v w ≈ E′ v′ (π w) and agreeing (after r) states.  Features
-- are compared exactly (≈), so no quantisation enters, and the class
-- of targets does not depend on a grid (the risk of UAT.md §4, phase 5).
-- With E v w = (adjacency, [v ≡ w]) the bijection matches the node
-- itself, its neighbours and its non-neighbours separately: refinement
-- on the edge-coloured complete graph.
--
--   WL n c d r E E′ h h′ v v′   v and v′ agree after r rounds
--   WLᴳ n c d r E E′ h h′       the graphs agree: some bijection π with
--                               WL r … v (π v) for every node v
--   WL-step                     agreeing after r + 1 rounds, the states
--                               after one network round agree after r
--   ⟦⟧ᵍ-wl                      every MPNN with R rounds takes equal
--                               values on graphs that agree after R
--   mp-wl                       so does every message-passing target
--                               with R rounds (UAT.Graph.MPNN), on the
--                               boxes: it is a limit of MPNNs with R
--                               rounds (relu-mpnn), in an Archimedean
--                               field (Within-all⇒≈)
--
-- The converse (every continuous target constant on refinement classes
-- is a message-passing target, or a limit of them) is open: UAT.md §5.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Graph.WL
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂; _×_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F hiding (zero)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; Within; mkWithin)
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 1/[1+]-half)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈; ∣∣≤-lower; ∣x-y∣≈∣y-x∣)
open import Upstream.Field.Abs F L using (∣-∣-tri)
open import Upstream.Complete F using (Within-all⇒≈)

open import UAT.Base F L using (Point; Tuple; _∈ᵀ[_,_]; IsPerm)
open import UAT.Graph.Base F L using (Edges; cat-≋; _∈ᴱ[_,_])
open import UAT.Net.Set F L using (SetNetᵈ; ⟦⟧ˢᵉᵗᵈ-symmetric)
open import UAT.Net.Graph F L using (MPNN; readout; round; msgs; step; ⟦_⟧ᵍ; rounds; ⟦⟧ˢᵉᵗᵈ-cong)
open import UAT.Graph.MPNN F L using (MP; ⟦_⟧ᵐᵖ; roundsᵗ; relu-mpnn)

------------------------------------------------------------------------
-- Refinement

module _ (n c : ℕ) where

  -- Points equal on the first d coordinates.
  _≋⟨_⟩_ : Point → ℕ → Point → Set ℓ
  x ≋⟨ d ⟩ y = ∀ i → i ℕ.< d → x i ≈ y i

  WL : (d r : ℕ) (E E′ : Edges) (h h′ : Tuple) → ℕ → ℕ → Set ℓ
  WL d zero    E E′ h h′ v v′ = h v ≋⟨ d ⟩ h′ v′
  WL d (suc r) E E′ h h′ v v′ =
    WL d r E E′ h h′ v v′ ×
    Σ[ π ∈ (ℕ → ℕ) ] (IsPerm n π ×
      (∀ w → w ℕ.< n → (E v w ≋⟨ c ⟩ E′ v′ (π w)) × WL d r E E′ h h′ w (π w)))

  WLᴳ : (d r : ℕ) (E E′ : Edges) (h h′ : Tuple) → Set ℓ
  WLᴳ d r E E′ h h′ = Σ[ π ∈ (ℕ → ℕ) ] (IsPerm n π × (∀ v → v ℕ.< n → WL d r E E′ h h′ v (π v)))

  WL⇒≋ : ∀ d r {E E′ h h′ v v′} → WL d r E E′ h h′ v v′ → h v ≋⟨ d ⟩ h′ v′
  WL⇒≋ d zero    p = p
  WL⇒≋ d (suc r) p = WL⇒≋ d r (proj₁ p)

  -- One round of a network, on nodes that agree after one round.
  agg : ∀ {d Dφ} (nets : ℕ → SetNetᵈ (c ℕ.+ d) Dφ) {E E′ h h′ v v′} →
        WL d 1 E E′ h h′ v v′ → ∀ j → step c nets n E h v j ≈ step c nets n E′ h′ v′ j
  agg {d} nets {E} {E′} {h} {h′} {v} {v′} (_ , π , p , f) j =
    trans (⟦⟧ˢᵉᵗᵈ-cong (nets j) n {y = λ w → msgs c E′ h′ v′ (π w)}
             (λ w w< → cat-≋ c (proj₁ (f w w<)) (proj₂ (f w w<))))
          (⟦⟧ˢᵉᵗᵈ-symmetric (nets j) n π p (msgs c E′ h′ v′))

  WL-step : ∀ {d Dφ} k (nets : ℕ → SetNetᵈ (c ℕ.+ d) Dφ) r {E E′ h h′ v v′} →
            WL d (suc r) E E′ h h′ v v′ →
            WL k r E E′ (step c nets n E h) (step c nets n E′ h′) v v′
  WL-step k nets zero {E} {E′} p    = λ j _ → agg nets {E} {E′} p j
  WL-step k nets (suc r) (q , π , p , f) =
    WL-step k nets r q , π , p , λ w w< → proj₁ (f w w<) , WL-step k nets r (proj₂ (f w w<))

  ⟦⟧ᵍ-wl : ∀ {d} (g : MPNN c d) {E E′ h h′} → WLᴳ d (rounds g) E E′ h h′ →
           ⟦ g ⟧ᵍ n E h ≈ ⟦ g ⟧ᵍ n E′ h′
  ⟦⟧ᵍ-wl (readout net) {h′ = h′} (π , p , f) =
    trans (⟦⟧ˢᵉᵗᵈ-cong net n (λ v v< → f v v<)) (⟦⟧ˢᵉᵗᵈ-symmetric net n π p h′)
  ⟦⟧ᵍ-wl (round k nets g) (π , p , f) =
    ⟦⟧ᵍ-wl g (π , p , λ v v< → WL-step k nets (rounds g) (f v v<))

------------------------------------------------------------------------
-- Message-passing targets respect refinement

mp-wl : IsArchimedean → ∀ {c n lE uE d l u} (T : MP c n lE uE d l u) {E E′ x x′} →
        _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᴱ[_,_] {n} {c} E′ lE uE →
        _∈ᵀ[_,_] {n} {d} x l u → _∈ᵀ[_,_] {n} {d} x′ l u →
        WLᴳ n c d (roundsᵗ c n lE uE T) E E′ x x′ →
        ⟦_⟧ᵐᵖ c n lE uE T E x ≈ ⟦_⟧ᵐᵖ c n lE uE T E′ x′
mp-wl arch {c} {n} {lE} {uE} {d} {l} {u} T {E} {E′} {x} {x′} E∈ E′∈ x∈ x′∈ wl =
  Within-all⇒≈ arch (λ m → close m)
  where
  t t′ : A
  t  = ⟦_⟧ᵐᵖ c n lE uE T E x
  t′ = ⟦_⟧ᵐᵖ c n lE uE T E′ x′

  close : ∀ m → Within 1/[1+ m ] t t′
  close m = mkWithin (∣∣≤-lower d≤) (∣∣≤-lower (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ t t′) d≤))
    where
    r  = relu-mpnn arch c n lE uE d l u T (m ⊗ 1)
    g  = proj₁ r
    r≡ = proj₁ (proj₂ r)
    ok = proj₂ (proj₂ r)

    g≈ : ⟦ g ⟧ᵍ n E x ≈ ⟦ g ⟧ᵍ n E′ x′
    g≈ = ⟦⟧ᵍ-wl n c g (≡.subst (λ R → WLᴳ n c d R E E′ x x′) (≡.sym r≡) wl)

    d≤ : ∣ t - t′ ∣ ≤ 1/[1+ m ]
    d≤ = ≤-respʳ-≈ (1/[1+]-half m)
           (∣-∣-tri (ok E x E∈ x∈)
                    (∣∣≤-resp-≈ (+-cong (sym g≈) refl)
                       (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ t′ (⟦ g ⟧ᵍ n E′ x′)) (ok E′ x′ E′∈ x′∈))))
