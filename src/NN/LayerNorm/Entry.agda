{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The entry law of layer norm (PLAN.md §4, "Set, graph and attention
-- models", step 6), in any lawful model, with the means as emitted
-- (a sum divided by d, d ≠ 0):
--
--   μ(i)     = (Σⱼ x(i, j)) / d
--   c(i, j)  = x(i, j) − μ(i)
--   v(i)     = (Σⱼ c(i, j)²) / d
--   y(i, k)  = (c(i, k) / √(v(i) + ε)) · γ(k) + β(k),   ε = 1 / 100000
--
-- ln-perm: layer norm is row equivariant (width d = suc d′), with the
-- divisor and √(v + ε) shown apart from 0 (NN.Positive: v is a mean of
-- squares, ε > 0), assuming only that √ is a congruence (LawfulDeriv).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty using (Scalar; _×_)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv)

module NN.LayerNorm.Entry {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (L : LawfulReal Rs ops s ℓ₂) where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality.Core as ≡

open import Linear.Index using (ι; _⊗_; P; π₁ⁱ; π₂ⁱ; idⁱ; ⟦⟧-id; ⟦⟧-π₁; ⟦⟧-π₂)
open import Linear.Index.Affine using (⟦_⟧ᵃ; idᵃ; ⟦⟧-fromⁱ; fromⁱ)
open import Linear.Einsum using (scatter-π₁)
import Linear.Shape as Sh
open import Signature.Linalg using (Tsr; module Reference)
open import Surface.Linalg using (Tm; Cx; _▸_; compile; ⟪_⟫; fst; snd; var; here; there)
open import NN.MLP using (Batch)
open import NN.LayerNorm
open import NN.Positive Rs ops s L using (ε; ε>0; √#0; D#0; 0≤÷; posℕ)
open import NN.Softmax.Stable using () renaming (divCong to divCong′)

open import Semantics.Reference (λ s → Semiring.rawSemiring (Rs s)) using (fromℕ)
open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ)
open LawfulReal L using (isFloatˢ; _#_; −-def; field′)
open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
open OrderedHeytingField field′ using (-‿cong; _≤_; ≤-respʳ-≈; 0≤+0<; square-nonneg) renaming (-_ to neg)
open import Linear.Sum.Ordered field′ using (∑ᶠ-nonneg)
open Semiring (Rs s) using (Carrier; _≈_; _*_; _+_; refl; trans; sym; reflexive; *-cong; +-cong)
open import Linear.Sum (Rs s) using (∑ᶠ-cong; ∑-cong)
open import Linear.Sum.Base (Semiring.rawSemiring (Rs s)) using (∑ᶠ; ∑)

private
  fl = isFloatˢ
  module O = RealOps ops
  module R′ = Semiring (Rs s)

  rd : ∀ Z (q : P Z) → ⟦ idᵃ Z ⟧ᵃ q ≡.≡ q
  rd Z q = ≡.trans (⟦⟧-fromⁱ (idⁱ Z) q) (⟦⟧-id Z q)

  rd₂ : ∀ {n d} (i : Fin n) (j : Fin d) → ⟦ fromⁱ (π₂ⁱ {ι n} {ι d}) ⟧ᵃ (i , j) ≡.≡ j
  rd₂ i j = ≡.trans (⟦⟧-fromⁱ π₂ⁱ (i , j)) (⟦⟧-π₂ i j)

  rd₁ : ∀ {n d} (i : Fin n) (j : Fin d) → ⟦ fromⁱ (π₁ⁱ {ι n} {ι d}) ⟧ᵃ (i , j) ≡.≡ i
  rd₁ i j = ≡.trans (⟦⟧-fromⁱ π₁ⁱ (i , j)) (⟦⟧-π₁ i j)


module Ln {n d : ℕ} {Γ : Cx} (x : Tm Γ (Batch n d s)) (p : Tm Γ (Tsr (ι d) s × Tsr (ι d) s))
          (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) where

  X : P (ι n ⊗ ι d) → Carrier
  X = ⟦ compile x ⟧ ρ
  G B : P (ι d) → Carrier
  G = proj₁ (⟦ compile p ⟧ ρ)
  B = proj₂ (⟦ compile p ⟧ ρ)

  σ₀ : ⟦ ⟪ Γ ▸ LI s fl {n} {d} ⟫ ⟧ₒ
  σ₀ = ρ , (X , (G , B))
  tμ : P (ι n) → Carrier
  tμ = ⟦ compile (μᵗ s fl {n} {d} {Γ}) ⟧ σ₀
  σ₁ : ⟦ ⟪ Γ ▸ LI s fl {n} {d} ▸ Tsr (ι n) s ⟫ ⟧ₒ
  σ₁ = σ₀ , tμ
  tc : P (ι n ⊗ ι d) → Carrier
  tc = ⟦ compile (cᵗ s fl {n} {d} {Γ}) ⟧ σ₁
  σ₂ : ⟦ ⟪ Γ ▸ LI s fl {n} {d} ▸ Tsr (ι n) s ▸ Batch n d s ⟫ ⟧ₒ
  σ₂ = σ₁ , tc
  tv : P (ι n) → Carrier
  tv = ⟦ compile (vᵗ s fl {n} {d} {Γ}) ⟧ σ₂
  σ₃ : ⟦ ⟪ Γ ▸ LI s fl {n} {d} ▸ Tsr (ι n) s ▸ Batch n d s ▸ Tsr (ι n) s ⟫ ⟧ₒ
  σ₃ = σ₂ , tv
  tY : P (ι n ⊗ ι d) → Carrier
  tY = ⟦ compile (yᵗ s fl {n} {d} {Γ}) ⟧ σ₃

  attn-stages : ∀ q → ⟦ compile (lnᵗ s fl x p) ⟧ ρ q ≡.≡ tY q
  attn-stages q = ≡.refl

  D : Carrier
  D = fromℕ s d

  -- The mean.
  μ-entry : D # R′.0# → ∀ i → tμ i ≈ O._÷_ s (∑ᶠ d (λ j → X (i , j))) D
  μ-entry D#0 i =
    divCong′ Rs ops s L D#0
      (trans (scatter-π₁ (Rs s) (ι n) (ι d) _ (⟦ idᵃ (ι n) ⟧ᵃ i))
             (∑-cong (Sh.ι d) (λ j → reflexive (≡.cong (λ q → X (q , j)) (≡.trans (rd (ι n) i) ≡.refl)))))
      refl

  -- The centred input.
  c-entry : ∀ i j → tc (i , j) ≈ O._−_ s (X (i , j)) (tμ i)
  c-entry i j = reflexive (≡.cong₂ (λ a b → O._−_ s (X a) (tμ b)) (rd (ι n ⊗ ι d) (i , j)) (rd₁ i j))

  -- The variance.
  v-entry : D # R′.0# → ∀ i → tv i ≈ O._÷_ s (∑ᶠ d (λ j → tc (i , j) * tc (i , j))) D
  v-entry D#0 i =
    divCong′ Rs ops s L D#0
      (trans (scatter-π₁ (Rs s) (ι n) (ι d) _ (⟦ idᵃ (ι n) ⟧ᵃ i))
             (∑-cong (Sh.ι d) (λ j → reflexive
               (≡.cong₂ (λ a b → tc a * tc b) (≡.cong (λ q → q , j) (rd (ι n) i)) (≡.cong (λ q → q , j) (rd (ι n) i))
                  ))))
      refl

  -- The output.
  y-exact : ∀ i k → tY (i , k) ≡.≡
            O._÷_ s (tc (⟦ idᵃ (ι n ⊗ ι d) ⟧ᵃ (⟦ idᵃ (ι n ⊗ ι d) ⟧ᵃ (i , k))))
                    (O.√ s (tv (⟦ fromⁱ (π₁ⁱ {ι n} {ι d}) ⟧ᵃ (⟦ idᵃ (ι n ⊗ ι d) ⟧ᵃ (i , k))) + ε))
            * G (⟦ fromⁱ (π₂ⁱ {ι n} {ι d}) ⟧ᵃ (i , k)) + B (⟦ fromⁱ (π₂ⁱ {ι n} {ι d}) ⟧ᵃ (i , k))
  y-exact i k = ≡.refl

  -- The output, as the layer-norm formula.
  y-entry : ∀ i k → tY (i , k) ≈ O._÷_ s (tc (i , k)) (O.√ s (tv i + ε)) * G k + B k
  y-entry i k =
    reflexive (≡.trans (y-exact i k)
    (≡.trans
      (≡.cong₂ (λ a b → O._÷_ s (tc a) (O.√ s (tv b + ε)) * G (⟦ fromⁱ (π₂ⁱ {ι n} {ι d}) ⟧ᵃ (i , k)) + B (⟦ fromⁱ (π₂ⁱ {ι n} {ι d}) ⟧ᵃ (i , k)))
         (≡.trans (≡.cong (⟦ idᵃ (ι n ⊗ ι d) ⟧ᵃ) (rd (ι n ⊗ ι d) (i , k))) (rd (ι n ⊗ ι d) (i , k)))
         (≡.trans (≡.cong (⟦ fromⁱ (π₁ⁱ {ι n} {ι d}) ⟧ᵃ) (rd (ι n ⊗ ι d) (i , k))) (rd₁ i k)))
      (≡.cong₂ (λ g b → O._÷_ s (tc (i , k)) (O.√ s (tv i + ε)) * g + b) (≡.cong G (rd₂ i k)) (≡.cong B (rd₂ i k)))))

-- Layer norm is equivariant in the rows: if the input rows of the
-- second are those of the first at π (and γ, β are equal), so are the
-- output rows (here with the divisor and the denominators apart from 0
-- as hypotheses; ln-perm below discharges them for d = suc d′).
module LnPerm (D′ : LawfulDeriv L) {n d : ℕ} {Γ Γ′ : Cx}
  (x : Tm Γ (Batch n d s)) (p : Tm Γ (Tsr (ι d) s × Tsr (ι d) s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ)
  (x′ : Tm Γ′ (Batch n d s)) (p′ : Tm Γ′ (Tsr (ι d) s × Tsr (ι d) s)) (ρ′ : ⟦ ⟪ Γ′ ⟫ ⟧ₒ)
  (π : Permutation′ n) (D#0 : fromℕ s d # R′.0#)
  (hX : ∀ i j → Ln.X x′ p′ ρ′ (i , j) ≈ Ln.X x p ρ (π ⟨$⟩ʳ i , j))
  (hP : ⟦ compile p′ ⟧ ρ′ ≡.≡ ⟦ compile p ⟧ ρ)
  (v#0 : ∀ i → O.√ s (Ln.tv x p ρ i + ε) # R′.0#) where

  private
    module A  = Ln x p ρ
    module A′ = Ln x′ p′ ρ′
    open LawfulDeriv D′ using (√-cong)
    pf : Fin n → Fin n
    pf i = π ⟨$⟩ʳ i
    minus-cong : ∀ {a a′ b b′} → a ≈ a′ → b ≈ b′ → O._−_ s a b ≈ O._−_ s a′ b′
    minus-cong pa pb = trans (−-def _ _) (trans (+-cong pa (-‿cong pb)) (sym (−-def _ _)))

  mean-perm : ∀ i → A′.tμ i ≈ A.tμ (pf i)
  mean-perm i =
    trans (A′.μ-entry D#0 i)
    (trans (divCong′ Rs ops s L D#0 (∑ᶠ-cong d (λ j → hX i j)) refl)
           (sym (A.μ-entry D#0 (pf i))))

  centre-perm : ∀ i j → A′.tc (i , j) ≈ A.tc (pf i , j)
  centre-perm i j =
    trans (A′.c-entry i j) (trans (minus-cong (hX i j) (mean-perm i)) (sym (A.c-entry (pf i) j)))

  var-perm : ∀ i → A′.tv i ≈ A.tv (pf i)
  var-perm i =
    trans (A′.v-entry D#0 i)
    (trans (divCong′ Rs ops s L D#0 (∑ᶠ-cong d (λ j → *-cong (centre-perm i j) (centre-perm i j))) refl)
           (sym (A.v-entry D#0 (pf i))))

  ln-perm : ∀ i k → A′.tY (i , k) ≈ A.tY (pf i , k)
  ln-perm i k =
    trans (A′.y-entry i k)
    (trans (+-cong (*-cong (sym (divCong′ Rs ops s L (v#0 (pf i)) (sym (centre-perm i k))
                                   (sym (√-cong (+-cong (var-perm i) refl)))))
                           (reflexive (≡.cong (λ P → proj₁ P k) hP)))
                   (reflexive (≡.cong (λ P → proj₂ P k) hP)))
           (sym (A.y-entry (pf i) k)))

-- Layer norm is equivariant in the rows, for any width d = suc d′: the
-- divisor d is positive, and so is v + ε (v a mean of squares, ε > 0),
-- so √(v + ε) # 0.  Needs only √ a congruence (LawfulDeriv).
ln-perm : (D′ : LawfulDeriv L) {n d′ : ℕ} {Γ Γ′ : Cx}
  (x : Tm Γ (Batch n (suc d′) s)) (p : Tm Γ (Tsr (ι (suc d′)) s × Tsr (ι (suc d′)) s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ)
  (x′ : Tm Γ′ (Batch n (suc d′) s)) (p′ : Tm Γ′ (Tsr (ι (suc d′)) s × Tsr (ι (suc d′)) s)) (ρ′ : ⟦ ⟪ Γ′ ⟫ ⟧ₒ)
  (π : Permutation′ n) →
  (∀ i j → Ln.X x′ p′ ρ′ (i , j) ≈ Ln.X x p ρ (π ⟨$⟩ʳ i , j)) →
  ⟦ compile p′ ⟧ ρ′ ≡.≡ ⟦ compile p ⟧ ρ →
  ∀ i k → Ln.tY x′ p′ ρ′ (i , k) ≈ Ln.tY x p ρ (π ⟨$⟩ʳ i , k)
ln-perm D′ {n} {d′} x p ρ x′ p′ ρ′ π hX hP =
  LnPerm.ln-perm D′ x p ρ x′ p′ ρ′ π (D#0 d′) hX hP v#0
  where
  module A = Ln x p ρ
  v≥0 : ∀ i → R′.0# ≤ A.tv i
  v≥0 i = ≤-respʳ-≈ (sym (A.v-entry (D#0 d′) i))
            (0≤÷ (∑ᶠ-nonneg (suc d′) (λ j → A.tc (i , j) * A.tc (i , j)) (λ j → square-nonneg _)) (posℕ d′))
  v#0 : ∀ i → O.√ s (A.tv i + ε) # R′.0#
  v#0 i = √#0 (0≤+0< (v≥0 i) ε>0)
