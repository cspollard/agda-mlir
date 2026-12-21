{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Padding the hidden width of the feed-forward networks (UAT.md, phase 6,
-- step 5).  NN.Transformer.blocks uses one hidden width w for every
-- block, while the blocks of a TNet (Deep D 1 D) have their own.
--
--   width N           the hidden width of N : Deep m 1 n
--   padFF w N         the same network at width w: the extra hidden units
--                     have zero weights in and out; its hidden width is w
--                     for every N, however N is built
--   wmax net          the largest hidden width of the blocks
--   padNet w net      every block's feed-forward network at width w
--   padNet-≈          the same semantics, when wmax net ≤ w
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Transformer.Width
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; map)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-split; Σ-zero)
open import UAT.Family using (pick; pick-<; pick-+)
open import UAT.Base F L using (Tuple)
open import UAT.Net.Deep F L using (Affine; module Affine; aff; Deep; out; hid; ⟦_⟧ᵈ; ⟦⟧ᵈ-cong; relu-cong; ≡⇒≈)
open import UAT.Net.Shallow F L using (relu)
open import UAT.Net.Transformer F L
open Block using () renaming (FF to ffnᴮ)

width : ∀ {m n} → Deep m 1 n → ℕ
width (hid {k = w} _ _) = w

padA : ∀ {m n} (w : ℕ) → Deep m 1 n → Affine m w
padA w (hid {k = k} A _) =
  record { W = λ j i → pick k (λ j′ → Affine.W A j′ i) (λ _ → 0#) j
         ; b = λ j → pick k (Affine.b A) (λ _ → 0#) j }

padB : ∀ {m n} (w : ℕ) → Deep m 1 n → Affine w n
padB w (hid {k = k} _ (out B)) =
  record { W = λ e j → pick k (λ j′ → Affine.W B e j′) (λ _ → 0#) j
         ; b = Affine.b B }

padFF : ∀ {m n} (w : ℕ) → Deep m 1 n → Deep m 1 n
padFF w N = hid {k = w} (padA w N) (out (padB w N))

pick-≥ : ∀ k (p q : ℕ → A) j → k ℕ.≤ j → pick k p q j ≡ q (j ∸ k)
pick-≥ k p q j k≤j =
  ≡.trans (≡.cong (pick k p q) (≡.sym (ℕP.m+[n∸m]≡n k≤j))) (pick-+ k p q (j ∸ k))

-- A sum whose terms from k on vanish stops at k.
Σ-trunc : ∀ k w (f : ℕ → A) → k ℕ.≤ w → (∀ j → k ℕ.≤ j → f j ≈ 0#) → (Σ[< w ] f) ≈ (Σ[< k ] f)
Σ-trunc k w f k≤w z =
  trans (≡⇒≈ (≡.cong (λ q → Σ[< q ] f) (≡.sym (ℕP.m+[n∸m]≡n k≤w))))
  (trans (Σ-split f k (w ∸ k))
  (trans (+-cong refl (trans (Σ-cong< (w ∸ k) (λ i _ → z (k ℕ.+ i) (ℕP.m≤m+n k i))) (Σ-zero (w ∸ k))))
         (+-identityʳ _)))

padFF-≈ : ∀ {m n} (N : Deep m 1 n) w → width N ℕ.≤ w → ∀ x e → ⟦ padFF w N ⟧ᵈ x e ≈ ⟦ N ⟧ᵈ x e
padFF-≈ {m} (hid {k = k} A (out B)) w k≤w x e =
  +-cong (trans (Σ-trunc k w _ k≤w tail)
                (Σ-cong< k (λ j j<k → *-cong (≡⇒≈ (pick-< k (λ j′ → Affine.W B e j′) (λ _ → 0#) j j<k))
                                              (relu-cong (hidden j j<k)))))
         refl
  where
  hidden : ∀ j → j ℕ.< k → aff (padA w (hid A (out B))) x j ≈ aff A x j
  hidden j j<k =
    +-cong (Σ-cong m (λ i → *-cong (≡⇒≈ (pick-< k (λ j′ → Affine.W A j′ i) (λ _ → 0#) j j<k)) refl))
           (≡⇒≈ (pick-< k (Affine.b A) (λ _ → 0#) j j<k))

  tail : ∀ j → k ℕ.≤ j →
         (Affine.W (padB w (hid A (out B))) e j * relu (aff (padA w (hid A (out B))) x j)) ≈ 0#
  tail j k≤j = trans (*-cong (≡⇒≈ (pick-≥ k (λ j′ → Affine.W B e j′) (λ _ → 0#) j k≤j)) refl) (zeroˡ _)

------------------------------------------------------------------------
-- Whole networks

wmax : ∀ {D} → TNet D → ℕ
wmax []       = 0
wmax (b ∷ bs) = width (ffnᴮ b) ℕ.⊔ wmax bs

padBlock : ∀ {D} → ℕ → Block D → Block D
padBlock w b = record { M = Block.M b ; FF = padFF w (ffnᴮ b) }

padNet : ∀ {D} → ℕ → TNet D → TNet D
padNet w = map (padBlock w)

padBlock-≈ : ∀ {D} w (b : Block D) → width (ffnᴮ b) ℕ.≤ w → ∀ μ n {X Y} → X ≈ᵗ[ n ] Y →
             ⟦ padBlock w b ⟧ᵇ μ n X ≈ᵗ[ n ] ⟦ b ⟧ᵇ μ n Y
padBlock-≈ w b b≤w μ n {X} {Y} X≈ i i<n e =
  +-cong (attn-cong μ n b X≈ X≈ i i<n e)
         (trans (padFF-≈ (ffnᴮ b) w b≤w (attn μ n b X i) e)
                (⟦⟧ᵈ-cong (ffnᴮ b) (λ c _ → attn-cong μ n b X≈ X≈ i i<n c) e))

padNet-≈ : ∀ {D} w (net : TNet D) → wmax net ℕ.≤ w → ∀ μ n {X Y} → X ≈ᵗ[ n ] Y →
           ⟦ padNet w net ⟧ᵗ μ n X ≈ᵗ[ n ] ⟦ net ⟧ᵗ μ n Y
padNet-≈ w []        _   μ n X≈ = X≈
padNet-≈ w (b ∷ net) m≤w μ n X≈ =
  padNet-≈ w net (ℕP.≤-trans (ℕP.m≤n⊔m (width (ffnᴮ b)) (wmax net)) m≤w) μ n
    (padBlock-≈ w b (ℕP.≤-trans (ℕP.m≤m⊔n (width (ffnᴮ b)) (wmax net)) m≤w) μ n X≈)
