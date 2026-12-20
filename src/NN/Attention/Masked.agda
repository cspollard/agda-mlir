{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The entry law of masked attention (PLAN.md §4, "Set, graph and
-- attention models", step 6), in any lawful model.  maskedAttnᵗ x m p
-- is attention with the n × n mask m added to the scaled scores before
-- the softmax:
--
--   U(h, i, j)  = Σ_c Q(i, h, c) K(j, h, c) / √k  +  m(i, j)
--   A(h, i, j)  = exp (U(h, i, j)) / Σⱼ′ exp (U(h, i, j′))
--   Y(i, e)     = Σ_{h, c} (Σⱼ A(h, i, j) V(j, h, c)) W_O(h, c, e)
--
-- masked-entry is the composite (the stages are U-entry, A-sum, Z-entry
-- and Y-entry; the projections are NN.Attention.Laws.proj-entry).  With
-- a mask of 0 it is NN.Attention.Entry.attn-entry.  The mask is a value:
-- −∞ above the diagonal in floats makes it causal, but the law is for
-- any m.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty using (Scalar; _×_)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module NN.Attention.Masked {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (L : LawfulReal Rs ops s ℓ₂) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Level using (lift)
import Relation.Binary.PropositionalEquality.Core as ≡

open import Linear.Index using (ι; _⊗_; P; idⁱ; ⟦⟧-id; π₂ⁱ; ⟦⟧-π₂)
open import Linear.Index.Affine using (⟦_⟧ᵃ; idᵃ; ⟦⟧-fromⁱ; fromⁱ)
import Linear.Einsum.Base
import Linear.Shape as Sh
open import Signature.Linalg using (Tsr; module Reference)
open import Surface.Linalg using (Tm; Cx; _▸_; compile; ⟪_⟫; fst; snd; var; here; there)
open import NN.MLP using (Batch)
open import NN.Attention
open import NN.Attention.Weights Rs s using (gᵃ; scatter-attn)
open import NN.Softmax.Stable using () renaming (softmaxᵗ-plain to softmax-plain; divCong to divCong′; fibre-sum#0 to fibre-sum#0′)

open import Semantics.Reference (λ s → Semiring.rawSemiring (Rs s)) using (fromℕ)
open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ; module Ar)
open LawfulReal L using (isFloatˢ)
open Semiring (Rs s) using (Carrier; _≈_; _*_; _+_; refl; trans; sym; reflexive; *-cong; +-cong)
open import Linear.Sum (Rs s) using (∑ᶠ-cong; ∑-cong)
open import Linear.Sum.Base (Semiring.rawSemiring (Rs s)) using (∑ᶠ; ∑)

private
  fl = isFloatˢ
  module O = RealOps ops

  rd : ∀ Z (q : P Z) → ⟦ idᵃ Z ⟧ᵃ q ≡.≡ q
  rd Z q = ≡.trans (⟦⟧-fromⁱ (idⁱ Z) q) (⟦⟧-id Z q)

module Mk {n d H k : ℕ} {Γ : Cx} (x : Tm Γ (Batch n d s)) (m : Tm Γ (Tsr (ι n ⊗ ι n) s))
          (p : Tm Γ (Params d H k s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) where

  S3 S4 Xm : _
  S3 = Tsr (ι n ⊗ ι H ⊗ ι k) s
  S4 = Tsr (ι H ⊗ ι n ⊗ ι n) s
  Xm = Batch n d s × (Tsr (ι n ⊗ ι n) s × Params d H k s)

  X : P (ι n ⊗ ι d) → Carrier
  X = ⟦ compile x ⟧ ρ
  M : P (ι n ⊗ ι n) → Carrier
  M = ⟦ compile m ⟧ ρ
  Pm : ⟦ Params d H k s ⟧ₒ
  Pm = ⟦ compile p ⟧ ρ
  WQ WK WV : P (ι d ⊗ ι H ⊗ ι k) → Carrier
  WQ = proj₁ (proj₁ Pm)
  WK = proj₂ (proj₁ Pm)
  WV = proj₁ (proj₂ Pm)
  WO : P (ι H ⊗ ι k ⊗ ι d) → Carrier
  WO = proj₂ (proj₂ Pm)

  σ₀ : ⟦ ⟪ Γ ▸ Xm ⟫ ⟧ₒ
  σ₀ = ρ , (X , (M , Pm))
  tQ : P (ι n ⊗ ι H ⊗ ι k) → Carrier
  tQ = ⟦ compile (qᵐ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₀
  σ₁ : ⟦ ⟪ Γ ▸ Xm ▸ S3 ⟫ ⟧ₒ
  σ₁ = σ₀ , tQ
  tK : P (ι n ⊗ ι H ⊗ ι k) → Carrier
  tK = ⟦ compile (kᵐ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₁
  σ₂ : ⟦ ⟪ Γ ▸ Xm ▸ S3 ▸ S3 ⟫ ⟧ₒ
  σ₂ = σ₁ , tK
  tV : P (ι n ⊗ ι H ⊗ ι k) → Carrier
  tV = ⟦ compile (vᵐ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₂
  σ₃ : ⟦ ⟪ Γ ▸ Xm ▸ S3 ▸ S3 ▸ S3 ⟫ ⟧ₒ
  σ₃ = σ₂ , tV
  tU : P (ι H ⊗ ι n ⊗ ι n) → Carrier
  tU = ⟦ compile (uᵐ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₃
  tA : P (ι H ⊗ ι n ⊗ ι n) → Carrier
  tA = ⟦ compile (aᵐ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₃
  σ₄ : ⟦ ⟪ Γ ▸ Xm ▸ S3 ▸ S3 ▸ S3 ▸ S4 ⟫ ⟧ₒ
  σ₄ = σ₃ , tA
  tZ : P (ι n ⊗ ι H ⊗ ι k) → Carrier
  tZ = ⟦ compile (mixᵗ s fl {n} {H} {k} {Γ ▸ Xm ▸ S3 ▸ S3 ▸ S3 ▸ S4} (var here) (var (there here))) ⟧ σ₄
  tY : P (ι n ⊗ ι d) → Carrier
  tY = ⟦ compile (oᵐ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₄

  -- The layer is the last stage.
  stages : ∀ q → ⟦ compile (maskedAttnᵗ s fl x m p) ⟧ ρ q ≡.≡ tY q
  stages q = ≡.refl

  tSd : P (ι H ⊗ ι n ⊗ ι n) → Carrier
  tSd = ⟦ compile (scoreᵗ s fl {n} {H} {k} {Γ ▸ Xm ▸ S3 ▸ S3 ▸ S3} (var (there (there here))) (var (there here))) ⟧ σ₃

  -- The scores Σ_c Q K.
  S-entry : ∀ h i j → tSd (h , i , j) ≈ ∑ᶠ k (λ c → tQ (i , h , c) * tK (j , h , c))
  S-entry h i j =
    Laws.score-entry Rs ops {Γ ▸ Xm ▸ S3 ▸ S3 ▸ S3} s fl {n = n} {H = H} {k = k}
      (var (there (there here))) (var (there here)) σ₃ h i j

  -- The scaled scores, the mask added.
  U-entry : ∀ h i j → tU (h , i , j) ≈ O._÷_ s (tSd (h , i , j)) (O.√ s (fromℕ s k)) + M (i , j)
  U-entry h i j = reflexive (≡.trans (U-exact (h , i , j))
    (≡.cong₂ (λ a b → O._÷_ s (tSd a) (O.√ s (fromℕ s k)) + M b)
       (≡.trans (≡.cong (⟦ idᵃ (ι H ⊗ ι n ⊗ ι n) ⟧ᵃ) (rd (ι H ⊗ ι n ⊗ ι n) (h , i , j))) (rd (ι H ⊗ ι n ⊗ ι n) (h , i , j)))
       (≡.trans (⟦⟧-fromⁱ (π₂ⁱ {ι H} {ι n ⊗ ι n}) (h , i , j)) (⟦⟧-π₂ h (i , j)))))
    where
    U-exact : ∀ q → tU q ≡.≡ O._÷_ s (tSd (⟦ idᵃ (ι H ⊗ ι n ⊗ ι n) ⟧ᵃ (⟦ idᵃ (ι H ⊗ ι n ⊗ ι n) ⟧ᵃ q)))
                                       (O.√ s (fromℕ s k))
                              + M (⟦ fromⁱ (π₂ⁱ {ι H} {ι n ⊗ ι n}) ⟧ᵃ q)
    U-exact q = ≡.refl

  -- The projections.
  Q-entry : ∀ i h c → tQ (i , h , c) ≈ ∑ᶠ d (λ j → X (i , j) * WQ (j , h , c))
  Q-entry i h c =
    Laws.proj-entry Rs ops {Γ ▸ Xm} s fl {n = n} {d = d} {H = H} {k = k}
      (fst (var here)) (fst (fst (snd (snd (var here))))) σ₀ i h c

  K-entry : ∀ i h c → tK (i , h , c) ≈ ∑ᶠ d (λ j → X (i , j) * WK (j , h , c))
  K-entry i h c =
    Laws.proj-entry Rs ops {Γ ▸ Xm ▸ S3} s fl {n = n} {d = d} {H = H} {k = k}
      (fst (var (there here))) (snd (fst (snd (snd (var (there here)))))) σ₁ i h c

  V-entry : ∀ i h c → tV (i , h , c) ≈ ∑ᶠ d (λ j → X (i , j) * WV (j , h , c))
  V-entry i h c =
    Laws.proj-entry Rs ops {Γ ▸ Xm ▸ S3 ▸ S3} s fl {n = n} {d = d} {H = H} {k = k}
      (fst (var (there (there here)))) (fst (snd (snd (snd (var (there (there here))))))) σ₂ i h c

  -- The weights: the softmax of the masked scores along j.
  A-sum : ∀ h i j → tA (h , i , j) ≈ O._÷_ s (O.e^ s (tU (h , i , j))) (∑ᶠ n (λ j′ → O.e^ s (tU (h , i , j′))))
  A-sum h i j =
    trans (softmax-plain Rs ops s L fl {Γ ▸ Xm ▸ S3 ▸ S3 ▸ S3} (gᵃ n H) _
             (uᵐ s fl {n} {d} {H} {k} {Γ}) σ₃ (h , i , j))
          (divCong′ Rs ops s L (fibre-sum#0′ Rs ops s L (gᵃ n H) tU (h , i , j) (h , i) ≡.refl) refl
                    (scatter-attn n H (λ q → O.e^ s (tU q)) h i))

  Z-entry : ∀ i h c → tZ (i , h , c) ≈ ∑ᶠ n (λ j → tA (h , i , j) * tV (j , h , c))
  Z-entry i h c =
    Laws.mix-entry Rs ops {Γ ▸ Xm ▸ S3 ▸ S3 ▸ S3 ▸ S4} s fl {n = n} {H = H} {k = k}
      (var here) (var (there here)) σ₄ i h c

  Y-entry : ∀ i e → tY (i , e) ≈ ∑ (Sh.ι H Sh.⊗ Sh.ι k) (λ { (h , c) → tZ (i , h , c) * WO (h , c , e) })
  Y-entry i e =
    Laws.out-entry Rs ops {Γ ▸ Xm ▸ S3 ▸ S3 ▸ S3 ▸ S4} s fl {n = n} {d = d} {H = H} {k = k}
      (mixᵗ s fl {n} {H} {k} (var here) (var (there here)))
      (snd (snd (snd (snd (var (there (there (there (there here))))))))) σ₄ i e

  -- The whole layer.
  masked-entry : ∀ i e → ⟦ compile (maskedAttnᵗ s fl x m p) ⟧ ρ (i , e)
                 ≈ ∑ (Sh.ι H Sh.⊗ Sh.ι k)
                     (λ { (h , c) → (∑ᶠ n (λ j → tA (h , i , j) * tV (j , h , c))) * WO (h , c , e) })
  masked-entry i e =
    trans (Y-entry i e) (∑-cong (Sh.ι H Sh.⊗ Sh.ι k) (λ { (h , c) → *-cong (Z-entry i h c) refl }))
