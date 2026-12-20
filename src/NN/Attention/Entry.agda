{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The entry laws of a whole attention layer, and its equivariance
-- (PLAN.md §4, "Set, graph and attention models", step 6), in any
-- lawful model.
--
-- For x : Tm Γ (Batch n d s), p : Tm Γ (Params d H k s) and an
-- environment ρ, write X for the input and Q, K, V, S, S′, A, Z for the
-- stage tensors the program computes (the semantics of `qᵗ`, `kᵗ`, …,
-- each in the environment of the ones before):
--
--   Q h c at i      Σⱼ X(i, j) W_Q(j, h, c)               (also K, V)
--   S(h, i, j)      Σ_c Q(i, h, c) K(j, h, c)
--   S′(h, i, j)     S(h, i, j) / √k
--   A(h, i, j)      exp (S′(h, i, j)) / Σⱼ′ exp (S′(h, i, j′))
--   Z(i, h, c)      Σⱼ A(h, i, j) V(j, h, c)
--   Y(i, e)         Σ_{h, c} Z(i, h, c) W_O(h, c, e)
--
-- attn-entry is the composite: Y is the Σ_{h,c} of the weighted sums
-- Σⱼ A V (the softmax-weighted aggregation of NN.Aggregate) times W_O,
-- with A the softmax weights (A-entry); attn-equivariant: if the
-- input rows are permuted by π, so are the rows of every stage.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty using (Scalar; _×_)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module NN.Attention.Entry {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (L : LawfulReal Rs ops s ℓ₂) where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Level using (lift)
import Relation.Binary.PropositionalEquality.Core as ≡

open import Linear.Index using (ι; _⊗_; P; idⁱ; ⟦⟧-id)
open import Linear.Index.Affine using (⟦_⟧ᵃ; idᵃ; ⟦⟧-fromⁱ; fromⁱ)
import Linear.Shape as Sh
open import Signature.Linalg using (Tsr; module Reference)
open import Surface.Linalg using (Tm; Cx; _▸_; compile; ⟪_⟫; fst; snd; var; here; there)
open import NN.MLP using (Batch)
open import NN.Attention
open import NN.Positive Rs ops s L using (rk#0)
import Linear.Einsum.Base
open import NN.Attention.Weights Rs s using (gᵃ; scatter-attn)
import NN.Attention.Equivariance Rs ops s L as Eqv
open import NN.Attention.Equivariance Rs ops s L using ()
open import NN.Softmax.Stable using () renaming (softmaxᵗ-plain to softmax-plain; divCong to divCong′; fibre-sum#0 to fibre-sum#0′)

open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ; module Ar)
open import Semantics.Reference (λ s → Semiring.rawSemiring (Rs s)) using (fromℕ)
open LawfulReal L using (isFloatˢ; _#_)
open Semiring (Rs s) using (Carrier; _≈_; _*_; refl; trans; sym; reflexive; *-cong)
open import Linear.Sum (Rs s) using (∑ᶠ-cong; ∑-cong)
open import Linear.Sum.Base (Semiring.rawSemiring (Rs s)) using (∑ᶠ; ∑)

private
  fl = isFloatˢ
  module O = RealOps ops
  module R′ = Semiring (Rs s)

module At {n d H k : ℕ} {Γ : Cx} (x : Tm Γ (Batch n d s)) (p : Tm Γ (Params d H k s))
         (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) where

  X : P (ι n ⊗ ι d) → Carrier
  X = ⟦ compile x ⟧ ρ
  Pm : ⟦ Params d H k s ⟧ₒ
  Pm = ⟦ compile p ⟧ ρ

  σ₀ : ⟦ ⟪ Γ ▸ (Batch n d s × Params d H k s) ⟫ ⟧ₒ
  σ₀ = ρ , (X , Pm)
  tQ : P (ι n ⊗ ι H ⊗ ι k) → Carrier
  tQ = ⟦ compile (qᵗ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₀
  σ₁ : ⟦ ⟪ Γ ▸ (Batch n d s × Params d H k s) ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ⟫ ⟧ₒ
  σ₁ = σ₀ , tQ
  tK : P (ι n ⊗ ι H ⊗ ι k) → Carrier
  tK = ⟦ compile (kᵗ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₁
  σ₂ : ⟦ ⟪ Γ ▸ (Batch n d s × Params d H k s) ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ⟫ ⟧ₒ
  σ₂ = σ₁ , tK
  tV : P (ι n ⊗ ι H ⊗ ι k) → Carrier
  tV = ⟦ compile (vᵗ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₂
  σ₃ : ⟦ ⟪ Γ ▸ (Batch n d s × Params d H k s) ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ⟫ ⟧ₒ
  σ₃ = σ₂ , tV
  tSd : P (ι H ⊗ ι n ⊗ ι n) → Carrier
  tSd = ⟦ compile (sdᵗ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₃
  tSc : P (ι H ⊗ ι n ⊗ ι n) → Carrier
  tSc = ⟦ compile (scᵗ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₃
  tA : P (ι H ⊗ ι n ⊗ ι n) → Carrier
  tA = ⟦ compile (aᵗ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₃
  σ₄ : ⟦ ⟪ Γ ▸ (Batch n d s × Params d H k s) ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι H ⊗ ι n ⊗ ι n) s ⟫ ⟧ₒ
  σ₄ = σ₃ , tA
  tZ : P (ι n ⊗ ι H ⊗ ι k) → Carrier
  tZ = ⟦ compile (zᵗ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₄
  tY : P (ι n ⊗ ι d) → Carrier
  tY = ⟦ compile (oᵗ s fl {n} {d} {H} {k} {Γ}) ⟧ σ₄

  -- The layer is the last stage.
  attn-stages : ∀ q → ⟦ compile (attnᵗ s fl x p) ⟧ ρ q ≡.≡ tY q
  attn-stages q = ≡.refl

  WQ WK WV : P (ι d ⊗ ι H ⊗ ι k) → Carrier
  WQ = proj₁ (proj₁ Pm)
  WK = proj₂ (proj₁ Pm)
  WV = proj₁ (proj₂ Pm)
  WO : P (ι H ⊗ ι k ⊗ ι d) → Carrier
  WO = proj₂ (proj₂ Pm)

  -- The projections.
  Q-entry : ∀ i h c → tQ (i , h , c) ≈ ∑ᶠ d (λ j → X (i , j) * WQ (j , h , c))
  Q-entry i h c =
    Laws.proj-entry Rs ops {Γ ▸ (Batch n d s × Params d H k s)} s fl {n = n} {d = d} {H = H} {k = k} (fst (var here)) (fst (fst (snd (var here)))) σ₀ i h c

  K-entry : ∀ i h c → tK (i , h , c) ≈ ∑ᶠ d (λ j → X (i , j) * WK (j , h , c))
  K-entry i h c =
    Laws.proj-entry Rs ops {Γ ▸ (Batch n d s × Params d H k s) ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s} s fl {n = n} {d = d} {H = H} {k = k}
      (fst (var (there here))) (snd (fst (snd (var (there here))))) σ₁ i h c

  V-entry : ∀ i h c → tV (i , h , c) ≈ ∑ᶠ d (λ j → X (i , j) * WV (j , h , c))
  V-entry i h c =
    Laws.proj-entry Rs ops {Γ ▸ (Batch n d s × Params d H k s) ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s} s fl
      {n = n} {d = d} {H = H} {k = k}
      (fst (var (there (there here)))) (fst (snd (snd (var (there (there here)))))) σ₂ i h c

  -- The scores.
  S-entry : ∀ h i j → tSd (h , i , j) ≈ ∑ᶠ k (λ c → tQ (i , h , c) * tK (j , h , c))
  S-entry h i j =
    Laws.score-entry Rs ops {Γ ▸ (Batch n d s × Params d H k s) ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s}
      s fl {n = n} {H = H} {k = k} (var (there (there here))) (var (there here)) σ₃ h i j

  -- The scale 1/√k, as the program computes it.
  rk : Carrier
  rk = O.√ s (fromℕ s k)

  Sc-entry : ∀ z → tSc z ≈ O._÷_ s (tSd z) rk
  Sc-entry z = reflexive (≡.cong (λ q → O._÷_ s (tSd q) rk) (idv z))
    where idv : ∀ q → ⟦ idᵃ (ι H ⊗ ι n ⊗ ι n) ⟧ᵃ q ≡.≡ q
          idv q = ≡.trans (⟦⟧-fromⁱ (idⁱ (ι H ⊗ ι n ⊗ ι n)) q) (⟦⟧-id (ι H ⊗ ι n ⊗ ι n) q)

  -- The weights: the softmax of the scaled scores along j.
  A-entry : ∀ h i j → tA (h , i , j)
            ≈ O._÷_ s (O.e^ s (tSc (h , i , j)))
                (Linear.Einsum.Base.scatter (Semiring.rawSemiring (Rs s)) (gᵃ n H) (λ q → O.e^ s (tSc q)) (h , i))
  A-entry h i j =
    softmax-plain Rs ops s L fl {Γ ▸ (Batch n d s × Params d H k s) ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s}
      (gᵃ n H) _ (scᵗ s fl {n} {d} {H} {k}) σ₃ (h , i , j)

  -- The mixes: the softmax-weighted sum of the values over j.
  Z-entry : ∀ i h c → tZ (i , h , c) ≈ ∑ᶠ n (λ j → tA (h , i , j) * tV (j , h , c))
  Z-entry i h c =
    Laws.mix-entry Rs ops {Γ ▸ (Batch n d s × Params d H k s) ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι H ⊗ ι n ⊗ ι n) s}
      s fl {n = n} {H = H} {k = k} (var here) (var (there here)) σ₄ i h c

  -- The output projection.
  Y-entry : ∀ i e → tY (i , e) ≈ ∑ (Sh.ι H Sh.⊗ Sh.ι k) (λ { (h , c) → tZ (i , h , c) * WO (h , c , e) })
  Y-entry i e =
    Laws.out-entry Rs ops {Γ ▸ (Batch n d s × Params d H k s) ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι n ⊗ ι H ⊗ ι k) s ▸ Tsr (ι H ⊗ ι n ⊗ ι n) s}
      s fl {n = n} {d = d} {H = H} {k = k} (zᵗ s fl {n} {d} {H} {k}) (snd (snd (snd (var (there (there (there (there here)))))))) σ₄ i e

  -- The whole layer: Σ_{h, c} (Σⱼ A(h, i, j) V(j, h, c)) W_O(h, c, e).
  attn-entry : ∀ i e → ⟦ compile (attnᵗ s fl x p) ⟧ ρ (i , e)
               ≈ ∑ (Sh.ι H Sh.⊗ Sh.ι k) (λ { (h , c) → (∑ᶠ n (λ j → tA (h , i , j) * tV (j , h , c))) * WO (h , c , e) })
  attn-entry i e =
    trans (Y-entry i e) (∑-cong (Sh.ι H Sh.⊗ Sh.ι k) (λ { (h , c) → *-cong (Z-entry i h c) refl }))

  -- The weights as a plain sum: exp S′(h, i, j) / Σⱼ′ exp S′(h, i, j′).
  A-sum : ∀ h i j → tA (h , i , j) ≈ O._÷_ s (O.e^ s (tSc (h , i , j))) (∑ᶠ n (λ j′ → O.e^ s (tSc (h , i , j′))))
  A-sum h i j =
    trans (A-entry h i j)
          (divCong′ Rs ops s L (fibre-sum#0′ Rs ops s L (gᵃ n H) tSc (h , i , j) (h , i) ≡.refl) refl
                    (scatter-attn n H (λ q → O.e^ s (tSc q)) h i))

-- Attention is equivariant: if the input rows of the second layer are
-- those of the first at π (and the parameters are equal), its output
-- rows are those of the first at π.  rk#0: the scale √k is apart from 0
-- (k > 0 in any lawful model).
module _ {n d H k : ℕ} {Γ Γ′ : Cx}
  (x : Tm Γ (Batch n d s)) (p : Tm Γ (Params d H k s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ)
  (x′ : Tm Γ′ (Batch n d s)) (p′ : Tm Γ′ (Params d H k s)) (ρ′ : ⟦ ⟪ Γ′ ⟫ ⟧ₒ)
  (π : Permutation′ n) (rk#0 : At.rk x p ρ # R′.0#)
  (hX : ∀ i j → At.X x′ p′ ρ′ (i , j) ≈ At.X x p ρ (π ⟨$⟩ʳ i , j))
  (hP : ⟦ compile p′ ⟧ ρ′ ≡.≡ ⟦ compile p ⟧ ρ) where

  private
    module A  = At x p ρ
    module A′ = At x′ p′ ρ′

  attn-equivariant′ : ∀ i e → ⟦ compile (attnᵗ s fl x′ p′) ⟧ ρ′ (i , e) ≈ ⟦ compile (attnᵗ s fl x p) ⟧ ρ (π ⟨$⟩ʳ i , e)
  attn-equivariant′ i e =
    Eqv.attn-core π A.rk rk#0 A.tQ A.tK A.tV A′.tQ A′.tK A′.tV A.tSd A.tSc A.tA A′.tSd A′.tSc A′.tA
      A.tZ A′.tZ A.WO A.tY A′.tY
      (λ i h c → trans (A′.Q-entry i h c) (trans (∑ᶠ-cong d (λ j → *-cong (hX i j) (reflexive (≡.cong (λ Pm → proj₁ (proj₁ Pm) (j , h , c)) hP)))) (sym (A.Q-entry (π ⟨$⟩ʳ i) h c))))
      (λ i h c → trans (A′.K-entry i h c) (trans (∑ᶠ-cong d (λ j → *-cong (hX i j) (reflexive (≡.cong (λ Pm → proj₂ (proj₁ Pm) (j , h , c)) hP)))) (sym (A.K-entry (π ⟨$⟩ʳ i) h c))))
      (λ i h c → trans (A′.V-entry i h c) (trans (∑ᶠ-cong d (λ j → *-cong (hX i j) (reflexive (≡.cong (λ Pm → proj₁ (proj₂ Pm) (j , h , c)) hP)))) (sym (A.V-entry (π ⟨$⟩ʳ i) h c))))
      A.S-entry A′.S-entry A.Sc-entry A′.Sc-entry A.A-entry A′.A-entry A.Z-entry A′.Z-entry
      A.Y-entry
      (λ i e → trans (A′.Y-entry i e) (∑-cong (Sh.ι H Sh.⊗ Sh.ι k) (λ { (h , c) → *-cong refl (reflexive (≡.cong (λ Pm → proj₂ (proj₂ Pm) (h , c , e)) hP)) })))
      i e

-- Attention is equivariant, for heads of width k = suc k′ (so the scale
-- √k is apart from 0: NN.Positive.rk#0).
attn-equivariant : ∀ {n d H k′ : ℕ} {Γ Γ′ : Cx}
  (x : Tm Γ (Batch n d s)) (p : Tm Γ (Params d H (suc k′) s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ)
  (x′ : Tm Γ′ (Batch n d s)) (p′ : Tm Γ′ (Params d H (suc k′) s)) (ρ′ : ⟦ ⟪ Γ′ ⟫ ⟧ₒ)
  (π : Permutation′ n) →
  (∀ i j → At.X x′ p′ ρ′ (i , j) ≈ At.X x p ρ (π ⟨$⟩ʳ i , j)) →
  ⟦ compile p′ ⟧ ρ′ ≡.≡ ⟦ compile p ⟧ ρ →
  ∀ i e → ⟦ compile (attnᵗ s fl x′ p′) ⟧ ρ′ (i , e) ≈ ⟦ compile (attnᵗ s fl x p) ⟧ ρ (π ⟨$⟩ʳ i , e)
attn-equivariant {k′ = k′} x p ρ x′ p′ ρ′ π hX hP =
  attn-equivariant′ x p ρ x′ p′ ρ′ π (rk#0 k′) hX hP
