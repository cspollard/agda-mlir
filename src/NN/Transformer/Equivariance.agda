{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Transformer blocks are permutation equivariant (PLAN.md §4, "Set,
-- graph and attention models", step 6), in the reference semantics of
-- any lawful model: with no positional encoding, permuting the token
-- rows of the input by π permutes the rows of the output by π.
--
--   residual-rowEq₂   x + l x is row equivariant when l is
--   attention-rowEq₂  attention is (NN.Attention.Entry)
--   block-rowEq₂      a block (attention and ffn, both residual)
--   blocks-rowEq₂     L blocks, by induction
--
-- in the form RowEq₂ of NN.Stack.Laws, for heads of width k = suc k′
-- (the scale √k is then apart from 0: NN.Positive.rk#0).  The feed-
-- forward network's is stackᶻ-rowEq₂; the ReLU respects ≈ because max is
-- the lattice join (LawfulTies, ⊔≈∨), so the block laws take LawfulDeriv
-- and LawfulTies (the same laws as UAT.Link.MLP.relu-sem).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies; ⊔≈∨)

module NN.Transformer.Equivariance {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (L : LawfulReal Rs ops s ℓ₂) where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Base using ([]; _∷_)
import Relation.Binary.PropositionalEquality.Core as ≡

open import Syntax.Ty using (_×_)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Linear.Index using (ι; _⊗_; P; idⁱ; ⟦⟧-id)
open import Linear.Index.Affine using (⟦_⟧ᵃ; idᵃ; ⟦⟧-fromⁱ)
open import Signature.Linalg using (Tsr; module Reference)
open import Surface.Linalg using (Tm; _▸_; compile; ⟪_⟫; fst; snd; var; here; body₁)
open import Level using (lift)
open import NN.MLP using (Batch)
open import NN.Layer using (Layer; Par; fwd; _▹_)
open import NN.Transformer
open import NN.Attention using (attention)
import NN.Attention.Entry Rs ops s L as AE
import NN.Stack as St

open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ; module Ar)
open LawfulReal L using (isFloatˢ; _#_)
open Semiring (Rs s) using (Carrier; _≈_; _+_; refl; trans; sym; reflexive; +-cong)
open St.Laws Rs ops using (RowEq₂; stackᶻ-rowEq₂; ▹-rowEq₂)

private
  fl = isFloatˢ
  module O = RealOps ops
  open import Semantics.Reference (λ s → Semiring.rawSemiring (Rs s)) using (fromℕ)

  rd : ∀ Z (q : P Z) → ⟦ idᵃ Z ⟧ᵃ q ≡.≡ q
  rd Z q = ≡.trans (⟦⟧-fromⁱ (idⁱ Z) q) (⟦⟧-id Z q)

-- The entries of x + l x.
residual-entry : ∀ {Γ n d} (l : Layer (Batch n d s) (Batch n d s)) (x : Tm Γ (Batch n d s))
                 (p : Tm Γ (Par l)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) q →
                 ⟦ compile (fwd (residual s fl l) x p) ⟧ ρ q ≈
                 ⟦ compile x ⟧ ρ q +
                 ⟦ compile (fwd l (fst (var here)) (snd (var here))) ⟧ (ρ , (⟦ compile x ⟧ ρ , ⟦ compile p ⟧ ρ)) q
residual-entry {n = n} {d} l x p ρ q =
  reflexive (≡.cong₂ (λ a b → ⟦ compile x ⟧ ρ a + ⟦ compile (fwd l (fst (var here)) (snd (var here))) ⟧ (ρ , (⟦ compile x ⟧ ρ , ⟦ compile p ⟧ ρ)) b)
                     (rd (ι n ⊗ ι d) q) (rd (ι n ⊗ ι d) q))

-- x + l x, row by row.
residual-rowEq₂ : ∀ {n d} {l : Layer (Batch n d s) (Batch n d s)} {π} →
                  RowEq₂ l π → RowEq₂ (residual s fl l) π
residual-rowEq₂ {l = l} {π} E x x′ p p′ ρ ρ′ hP h z k =
  trans (residual-entry l x′ p′ ρ′ (z , k))
  (trans (+-cong (h z k)
            (E (fst (var here)) (fst (var here)) (snd (var here)) (snd (var here))
               (ρ , (⟦ compile x ⟧ ρ , ⟦ compile p ⟧ ρ)) (ρ′ , (⟦ compile x′ ⟧ ρ′ , ⟦ compile p′ ⟧ ρ′))
               hP h z k))
         (sym (residual-entry l x p ρ (π z , k))))

-- Attention is row equivariant (NN.Attention.Entry.attn-equivariant),
-- for heads of width k = suc k′.
attention-rowEq₂ : ∀ {n d H k′} (π : Permutation′ n) →
                   RowEq₂ (attention s fl n d H (suc k′)) (π ⟨$⟩ʳ_)
attention-rowEq₂ π x x′ p p′ ρ ρ′ hP h z e =
  AE.attn-equivariant x p ρ x′ p′ ρ′ π h hP z e

-- The feed-forward network is (NN.Stack.Laws.stackᶻ-rowEq₂), since the
-- ReLU respects ≈: max is the lattice join (LawfulTies, ⊔≈∨), a
-- congruence.
module _ (D′ : LawfulDeriv L) (ties : LawfulTies L) where

  relu-cong : ∀ {a b} → a ≈ b →
              Ar.⟦ body₁ (reluB s fl) ⟧ (a , lift _) ≈ Ar.⟦ body₁ (reluB s fl) ⟧ (b , lift _)
  relu-cong e = trans (⊔≈∨ D′ ties _ _) (trans (⊔-cong e refl) (sym (⊔≈∨ D′ ties _ _)))
    where open IsPseudoOrderedLattice (LawfulDeriv.isLattice D′) using (⊔-cong)

  ffn-rowEq₂ : ∀ n d w (π : Fin n → Fin n) → RowEq₂ (ffn s fl n d w) π
  ffn-rowEq₂ n d w π = stackᶻ-rowEq₂ s fl (reluB s fl) (ι n) _ π relu-cong d (w ∷ []) d

  block-rowEq₂ : ∀ n d H k′ w (π : Permutation′ n) →
                 RowEq₂ (block s fl n d H (suc k′) w) (π ⟨$⟩ʳ_)
  block-rowEq₂ n d H k′ w π =
    ▹-rowEq₂ {L₁ = residual s fl (attention s fl n d H (suc k′))} {L₂ = residual s fl (ffn s fl n d w)}
      (residual-rowEq₂ {n} {d} {attention s fl n d H (suc k′)} {π ⟨$⟩ʳ_} (attention-rowEq₂ π))
      (residual-rowEq₂ {n} {d} {ffn s fl n d w} {π ⟨$⟩ʳ_} (ffn-rowEq₂ n d w (π ⟨$⟩ʳ_)))

  idᴸ-rowEq₂ : ∀ n d (π : Fin n → Fin n) → RowEq₂ (idᴸ s fl {Batch n d s}) π
  idᴸ-rowEq₂ n d π x x′ p p′ ρ ρ′ hP h = h

  -- L blocks, by induction.
  blocks-rowEq₂ : ∀ L n d H k′ w (π : Permutation′ n) →
                  RowEq₂ (blocks s fl L n d H (suc k′) w) (π ⟨$⟩ʳ_)
  blocks-rowEq₂ zero    n d H k′ w π = idᴸ-rowEq₂ n d (π ⟨$⟩ʳ_)
  blocks-rowEq₂ (suc L) n d H k′ w π =
    ▹-rowEq₂ {L₁ = block s fl n d H (suc k′) w} {L₂ = blocks s fl L n d H (suc k′) w}
      (block-rowEq₂ n d H k′ w π) (blocks-rowEq₂ L n d H k′ w π)
