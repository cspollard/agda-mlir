{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Layout of a token (UAT.md, phase 6, step 2): reading and writing
-- blocks of coordinates, in the residual stream of a transformer.
--
-- A block adds to a token, so a layer of a ReLU network is written into
-- coordinates that hold 0 (fresh ones).  Reading a block of coordinates is
-- an affine map, which the next layer absorbs.
--
--   Sel D m o          Aᴰ → Aᵐ, y ↦ (y o, …, y (o + m − 1))   (aff-Sel)
--   Wr p D q           Aᵖ → Aᴰ, v ↦ v placed at q, q + 1, …   (aff-Wr-hit, -miss)
--   idAff k            Aᵏ → Aᵏ, the identity                   (aff-id)
--   Off q p e          e is not one of q, …, q + p − 1
--   Fresh o y          y e ≈ 0 for e ≥ o
--   wblock p q N       the feed-forward block that adds N's p outputs to
--                      the coordinates q, …, q + p − 1: (⟦wblock⟧, -hit,
--                      -miss) a coordinate that holds 0 gets the output,
--                      the others are unchanged
--   poolB D m r o      the attention block with Q = K = 0 that adds
--                      μ · Σⱼ (x j r, …, x j (r + m − 1)) to the
--                      coordinates o, …, o + m − 1 of every token
--                      (pool-hit, pool-miss)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Transformer.Layout
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; _≢_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-zero)
open import Upstream.Series.Base F L using (δ; Σ-δ; δ-≢)

open import UAT.Base F L using (Point; Tuple)
open import UAT.Net.Deep F L using (Deep; Affine; out; hid; aff; ⟦_⟧ᵈ; ⟦⟧ᵈ-cong; _∘ᵃ_; aff-∘; post; ⟦post⟧; ≡⇒≈)
open import UAT.Net.Transformer F L

------------------------------------------------------------------------
-- Index arithmetic

δ-+ : ∀ o i j → δ (o ℕ.+ i) (o ℕ.+ j) ≡ δ i j
δ-+ zero    i j = ≡.refl
δ-+ (suc o) i j = δ-+ o i j

-- e is not one of q, …, q + p − 1.
Off : ℕ → ℕ → ℕ → Set
Off q p e = ∀ j → j ℕ.< p → e ≢ q ℕ.+ j

below⇒Off : ∀ {q e} p → e ℕ.< q → Off q p e
below⇒Off {q} p e<q j j<p e≡ =
  ℕP.<-irrefl ≡.refl (ℕP.≤-<-trans (ℕP.m≤m+n q j) (≡.subst (ℕ._< q) e≡ e<q))

beyond⇒Off : ∀ {q e} p → q ℕ.+ p ℕ.≤ e → Off q p e
beyond⇒Off {q} p q+p≤e j j<p e≡ =
  ℕP.<-irrefl ≡.refl (ℕP.<-≤-trans (ℕP.+-monoʳ-< q j<p) (ℕP.≤-trans q+p≤e (ℕP.≤-reflexive e≡)))

-- Fresh coordinates.
Fresh : ℕ → Point → Set _
Fresh o y = ∀ e → o ℕ.≤ e → y e ≈ 0#

------------------------------------------------------------------------
-- Reading, writing, identity

Sel : (D m o : ℕ) → Affine D m
Sel D m o = record { W = λ j i → δ (o ℕ.+ j) i ; b = λ _ → 0# }

aff-Sel : ∀ {D m o} → o ℕ.+ m ℕ.≤ D → ∀ y j → j ℕ.< m → aff (Sel D m o) y j ≈ y (o ℕ.+ j)
aff-Sel {D} {m} {o} o+m≤D y j j<m =
  trans (+-identityʳ _)
        (Σ-δ D (o ℕ.+ j) y (ℕP.<-≤-trans (ℕP.+-monoʳ-< o j<m) o+m≤D))

Wr : (p D q : ℕ) → Affine p D
Wr p D q = record { W = λ e j → δ e (q ℕ.+ j) ; b = λ _ → 0# }

aff-Wr-hit : ∀ p D q (v : Point) j → j ℕ.< p → aff (Wr p D q) v (q ℕ.+ j) ≈ v j
aff-Wr-hit p D q v j j<p =
  trans (+-identityʳ _)
  (trans (Σ-cong< p (λ i _ → *-cong (≡⇒≈ (δ-+ q j i)) refl))
         (Σ-δ p j v j<p))

aff-Wr-miss : ∀ p D q (v : Point) e → Off q p e → aff (Wr p D q) v e ≈ 0#
aff-Wr-miss p D q v e off =
  trans (+-identityʳ _)
  (trans (Σ-cong< p (λ j j<p → trans (*-cong (δ-≢ (off j j<p)) refl) (zeroˡ _)))
         (Σ-zero p))

idAff : ∀ k → Affine k k
idAff k = record { W = λ j i → δ j i ; b = λ _ → 0# }

aff-id : ∀ k (y : Point) j → j ℕ.< k → aff (idAff k) y j ≈ y j
aff-id k y j j<k = trans (+-identityʳ _) (Σ-δ k j y j<k)

------------------------------------------------------------------------
-- A feed-forward block that writes

wblock : ∀ {D} (p q : ℕ) → Deep D 1 p → Block D
wblock {D} p q N = ffnBlock (post (Wr p D q) N)

⟦wblock⟧ : ∀ {D} p q (N : Deep D 1 p) μ n X i e →
           ⟦ wblock p q N ⟧ᵇ μ n X i e ≈ (X i e + aff (Wr p D q) (⟦ N ⟧ᵈ (X i)) e)
⟦wblock⟧ {D} p q N μ n X i e =
  trans (⟦ffnBlock⟧ (post (Wr p D q) N) μ n X i e) (+-cong refl (⟦post⟧ (Wr p D q) N (X i) e))

wblock-hit : ∀ {D} p q (N : Deep D 1 p) μ n X i j → j ℕ.< p → X i (q ℕ.+ j) ≈ 0# →
             ⟦ wblock p q N ⟧ᵇ μ n X i (q ℕ.+ j) ≈ ⟦ N ⟧ᵈ (X i) j
wblock-hit {D} p q N μ n X i j j<p z =
  trans (⟦wblock⟧ p q N μ n X i (q ℕ.+ j))
  (trans (+-cong z (aff-Wr-hit p D q (⟦ N ⟧ᵈ (X i)) j j<p)) (+-identityˡ _))

wblock-miss : ∀ {D} p q (N : Deep D 1 p) μ n X i e → Off q p e →
              ⟦ wblock p q N ⟧ᵇ μ n X i e ≈ X i e
wblock-miss {D} p q N μ n X i e off =
  trans (⟦wblock⟧ p q N μ n X i e)
  (trans (+-cong refl (aff-Wr-miss p D q (⟦ N ⟧ᵈ (X i)) e off)) (+-identityʳ _))

------------------------------------------------------------------------
-- An attention block that pools and writes

-- The map y ↦ (y r, …, y (r + m − 1)) placed at o, …, o + m − 1.
poolT : (D m r o : ℕ) → Affine D D
poolT D m r o = Wr m D o ∘ᵃ Sel D m r

poolM : (D m r o : ℕ) → ℕ → ℕ → A
poolM D m r o = Affine.W (poolT D m r o)

poolB : (D m r o : ℕ) → Block D
poolB D m r o = attnBlock (poolM D m r o)

-- The matrix, as the affine map (its bias is 0).
lin-poolT : ∀ D m r o (y : Point) e → lin D (poolM D m r o) y e ≈ aff (poolT D m r o) y e
lin-poolT D m r o y e =
  trans (sym (+-identityʳ _)) (+-cong refl (sym bias))
  where
  bias : Affine.b (poolT D m r o) e ≈ 0#
  bias = trans (+-cong (trans (Σ-cong< m (λ l _ → zeroʳ _)) (Σ-zero m)) refl) (+-identityˡ 0#)

pool-hit : ∀ D m r o μ n X i t → t ℕ.< m → r ℕ.+ m ℕ.≤ D → X i (o ℕ.+ t) ≈ 0# →
           ⟦ poolB D m r o ⟧ᵇ μ n X i (o ℕ.+ t) ≈ (μ * (Σ[< n ] λ j → X j (r ℕ.+ t)))
pool-hit D m r o μ n X i t t<m r+m≤D z =
  trans (⟦attnBlock⟧ {D} (poolM D m r o) μ n X i (o ℕ.+ t))
  (trans (+-cong z refl) (trans (+-identityˡ _) (*-cong refl (Σ-cong n (λ j → entry (X j))))))
  where
  entry : ∀ y → lin D (poolM D m r o) y (o ℕ.+ t) ≈ y (r ℕ.+ t)
  entry y =
    trans (lin-poolT D m r o y (o ℕ.+ t))
    (trans (aff-∘ (Wr m D o) (Sel D m r) y (o ℕ.+ t))
    (trans (aff-Wr-hit m D o (aff (Sel D m r) y) t t<m)
           (aff-Sel r+m≤D y t t<m)))

pool-miss : ∀ D m r o μ n X i e → Off o m e →
            ⟦ poolB D m r o ⟧ᵇ μ n X i e ≈ X i e
pool-miss D m r o μ n X i e off =
  trans (⟦attnBlock⟧ {D} (poolM D m r o) μ n X i e)
  (trans (+-cong refl (trans (*-cong refl (trans (Σ-cong n (λ j → entry (X j))) (Σ-zero n))) (zeroʳ μ)))
         (+-identityʳ _))
  where
  entry : ∀ y → lin D (poolM D m r o) y e ≈ 0#
  entry y =
    trans (lin-poolT D m r o y e)
    (trans (aff-∘ (Wr m D o) (Sel D m r) y e) (aff-Wr-miss m D o (aff (Sel D m r) y) e off))
