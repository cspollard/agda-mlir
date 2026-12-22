{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The link to the compiler for transformers (UAT.md, phase 6, step 5):
-- NN.Transformer's blocks, with W_Q = W_K = 0, compute the semantics
-- UAT.Net.Transformer.⟦_⟧ᵗ, and the theorems of UAT.Transformer.* hold
-- for the compiled models.
--
--   μ₀ n k           the weight every softmax entry takes when all scores
--                    are equal: e₀ / (n e₀), e₀ = exp (0 / √k)
--   Mean-μ₀          n μ₀ ≈ 1 (for n > 0)
--   attn-link        the compiled attention at parameters attnP b is
--                    x_i ↦ μ₀ Σⱼ M x_j  (heads 1, width k = D + 1)
--   block-link, blocks-link
--                    a block, and L blocks, row by row
--   transformer-equivariant-nn, transformer-pos-nn
--                    UAT.Transformer.Equivariant and Positional for the
--                    compiled models; each also says that the width D
--                    holds the d₁ outputs after the inputs, so the bound
--                    is about entries that exist
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)

module UAT.Link.Transformer
  {k ℓ ℓ₂} (Rs : Scalar → Semiring k ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (law : LawfulReal Rs ops s ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law) where

open import Data.Fin.Base using (Fin; zero; toℕ; inject₁)
open import Data.Fin.Properties using (toℕ-inject₁)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import Syntax.Ty using (Obj; _×_)
open import Linear.Index using (Prod; ι; _⊗_; P)
open import Signature.Linalg using (Tsr; module Reference)
open import NN.Layer using (Layer; Par; fwd; model)
open import NN.MLP using (Batch)
open import Surface.Linalg using (Tm; Cx; _▸_; ⟪_⟫; compile; fst; snd; var; here; there)
open import NN.Attention using (Params; attention; attnᵗ)
import NN.Attention.Entry Rs ops s law as AE
open import NN.Positive Rs ops s law using (rk#0)
import Linear.Shape as Sh
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Exp.Bundles using (OrderedHeytingFieldWithExp)

open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ)
open import Semantics.Reference (λ s → Semiring.rawSemiring (Rs s)) using (fromℕ)
open LawfulReal law using (isFloatˢ; isOrderedHeytingField; _#_; _<_; ÷-def; withExp; field′)
open LawfulDeriv dlaw using (isLattice; isArchimedean)
open Semiring (Rs s) using (Carrier; _≈_; _+_; _*_; reflexive; 0#; 1#)
open OrderedHeytingFieldWithExp withExp using (exp-cong; exp-pos)

F = isOrderedHeytingField
L = isLattice

private
  module O = RealOps ops

open IsOrderedHeytingField F
  using (refl; sym; trans; +-cong; *-cong; _≤_; _-_; *-identityˡ; +-identityʳ; +-identityˡ; <-≤-trans; <⇒≤; *-comm; zeroˡ; zeroʳ)
open import Data.Real.Abstract.Field.Properties F using (0<⇒#0)
open import Upstream.Field.Properties F using (*-cancelʳ)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-*ʳ; Σ-*ˡ)
open import Upstream.Series.Base F L using (δ; Σ-δ; Σ-0*; δ-≢)
open import Linear.Sum (Rs s) using (∑ᶠ-cong; ∑-cong; ∑ᶠ-0; ∑ᶠ-δʳ)
open import Linear.Sum.Base (Semiring.rawSemiring (Rs s)) using (∑ᶠ; ∑; δᶠ)
open import Linear.Sum.Ordered field′ using (∑ᶠ-pos)
open import UAT.Link.ActMLP Rs ops s law dlaw using (∑-Σ)
open import NN.Softmax.Stable using () renaming (divCong to divCong′)
open import UAT.Base F L using (Point; Tuple)
open import UAT.Net.Transformer F L
  using (Block; lin; TNet; ⟦_⟧ᵗ; ⟦_⟧ᵇ; _≈ᵗ[_]_; Mean; padᵗ; projᵗ; padᵗ-<; padᵗ-≥) renaming (attn to attnᵖ; ffn to ffnᵖ)
open Block using (M)
open Block using () renaming (FF to ffnᴮ)
open import UAT.Act.Base F L using (⟦⟧ᵈ⟨relu⟩)
open import UAT.Net.Deep F L using (Deep; ⟦_⟧ᵈ) renaming (≡⇒≈ to ≡⇒≈′)
open import UAT.Transformer.Width F L using (width; padFF; padFF-≈; wmax; padNet; padNet-≈; padBlock)
open import UAT.Link.Set Rs ops s law dlaw ties using (module RA; vN; fromTuple)
open import UAT.Link.ActRows Rs ops s law dlaw using (widths; rowᵖ)
import NN.Transformer as NT
import NN.Stack as St
import NN.Transformer.Equivariance Rs ops s law as TE
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Sum.Base as Sum using (_⊎_)
import Data.Nat.Properties
open import Linear.Index using (idⁱ; ⟦⟧-id)
open import Linear.Index.Affine using (⟦_⟧ᵃ; idᵃ; ⟦⟧-fromⁱ)
open import UAT.Family using (pick; pick-<; pick-+)
open import UAT.Base F L using (_∈ᵀ[_,_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import UAT.Transformer.Target F L using (Equivariant; IsUCᵗ)
open import UAT.Transformer.Equivariant F L using (relu-transformer-equivariant)
open import UAT.Transformer.Positional F L using (relu-transformer-pos) renaming (posEnc to posEncᵖ)
open import UAT.Transformer.Width F L using (pick-≥)
open import Level using (lift)
open import Data.Unit.Base using (tt)

------------------------------------------------------------------------
-- The weights when all scores are equal

-- exp of the score 0 / √k, and the weight e₀ / (n e₀).
e₀ : ℕ → Carrier
e₀ k = O.e^ s (O._÷_ s 0# (O.√ s (fromℕ s k)))

T₀ : ℕ → ℕ → Carrier
T₀ n k = ∑ᶠ n (λ _ → e₀ k)

μ₀ : ℕ → ℕ → Carrier
μ₀ n k = O._÷_ s (e₀ k) (T₀ n k)

T₀#0 : ∀ n k → Fin n → T₀ n k # 0#
T₀#0 n k j = 0<⇒#0 (∑ᶠ-pos n (λ _ → e₀ k) (λ _ → <⇒≤ (exp-pos _)) j (exp-pos _))

-- n μ₀ = 1.
Mean-μ₀ : ∀ n k → Fin n → (Σ[< n ] λ _ → μ₀ n k) ≈ 1#
Mean-μ₀ n k j =
  *-cancelʳ (T₀#0 n k j)
    (trans (trans (sym (Σ-*ʳ (T₀ n k) (λ _ → μ₀ n k) n))
                  (trans (Σ-cong n (λ _ → ÷-def (e₀ k) (T₀#0 n k j)))
                         (sym (∑-Σ n (λ _ → e₀ k)))))
           (sym (*-identityˡ (T₀ n k))))

------------------------------------------------------------------------
-- Attention with W_Q = W_K = 0: heads 1, width k = D + 1

-- W_V (j, 0, c) = M c j, W_O (0, c, e) = [c = e].
attnP : ∀ {D} → Block D → ⟦ Params D 1 (ℕ.suc D) s ⟧ₒ
attnP b = ((λ _ → 0#) , (λ _ → 0#))
        , ((λ { (j , h , c) → M b (toℕ c) (toℕ j) }) , (λ { (h , c , e) → δᶠ c (inject₁ e) }))

sum-δ : ∀ m (Z W : Fin m → Carrier) (a : Fin m) → (∀ c → W c ≈ δᶠ c a) → ∑ᶠ m (λ c → Z c * W c) ≈ Z a
sum-δ m Z W a eq = trans (∑ᶠ-cong m (λ c → *-cong refl (eq c))) (∑ᶠ-δʳ m a Z)

module AttnLink {n D : ℕ} {Γ : Cx} (x : Tm Γ (Batch n D s)) (p : Tm Γ (Params D 1 (ℕ.suc D) s))
  (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) (X : Tuple) (hX : ∀ i j → ⟦ compile x ⟧ ρ (i , j) ≈ X (toℕ i) (toℕ j))
  (b : Block D) (hp : ⟦ compile p ⟧ ρ ≡ attnP b) where

  module A = AE.At x p ρ

  Q0 : ∀ i h c → A.tQ (i , h , c) ≈ 0#
  Q0 i h c =
    trans (A.Q-entry i h c)
      (trans (∑ᶠ-cong D (λ j → trans (*-cong refl (reflexive (≡.cong (λ Pm → proj₁ (proj₁ Pm) (j , h , c)) hp))) (zeroʳ _)))
             (∑ᶠ-0 D))

  K0 : ∀ i h c → A.tK (i , h , c) ≈ 0#
  K0 i h c =
    trans (A.K-entry i h c)
      (trans (∑ᶠ-cong D (λ j → trans (*-cong refl (reflexive (≡.cong (λ Pm → proj₂ (proj₁ Pm) (j , h , c)) hp))) (zeroʳ _)))
             (∑ᶠ-0 D))

  S0 : ∀ h i j → A.tSd (h , i , j) ≈ 0#
  S0 h i j =
    trans (A.S-entry h i j)
      (trans (∑ᶠ-cong (ℕ.suc D) (λ c → trans (*-cong (Q0 i h c) (K0 j h c)) (zeroˡ 0#))) (∑ᶠ-0 (ℕ.suc D)))

  Sc0 : ∀ h i j → A.tSc (h , i , j) ≈ O._÷_ s 0# A.rk
  Sc0 h i j = trans (A.Sc-entry (h , i , j)) (divCong′ Rs ops s law (rk#0 D) (S0 h i j) refl)

  E0 : ∀ h i j → O.e^ s (A.tSc (h , i , j)) ≈ e₀ (ℕ.suc D)
  E0 h i j = exp-cong (Sc0 h i j)

  -- every softmax weight is μ₀
  wA : ∀ h i (j : Fin n) → A.tA (h , i , j) ≈ μ₀ n (ℕ.suc D)
  wA h i j =
    trans (A.A-sum h i j)
          (sym (divCong′ Rs ops s law (T₀#0 n (ℕ.suc D) j) (sym (E0 h i j))
                         (∑ᶠ-cong n (λ j′ → sym (E0 h i j′)))))

  vlin : ∀ (e : Fin D) j → A.tV (j , zero , inject₁ e) ≈ lin D (M b) (X (toℕ j)) (toℕ e)
  vlin e j =
    trans (A.V-entry j zero (inject₁ e))
      (trans (∑ᶠ-cong D (λ d′ → trans (*-cong (hX j d′)
                 (trans (reflexive (≡.cong (λ Pm → proj₁ (proj₂ Pm) (d′ , zero , inject₁ e)) hp))
                        (reflexive (≡.cong (λ q → M b q (toℕ d′)) (toℕ-inject₁ e)))))
                 (*-comm _ _)))
             (∑-Σ D (λ d′ → M b (toℕ e) d′ * X (toℕ j) d′)))

  attn-link : ∀ i (e : Fin D) →
              A.tY (i , e) ≈ (μ₀ n (ℕ.suc D) * (Σ[< n ] λ j → lin D (M b) (X j) (toℕ e)))
  Ypart : ∀ i (e : Fin D) →
          ∑ᶠ (ℕ.suc D) (λ c → A.tZ (i , zero , c) * A.WO (zero , c , e)) ≈ A.tZ (i , zero , inject₁ e)
  Ypart i e =
    sum-δ (ℕ.suc D) (λ c → A.tZ (i , zero , c)) (λ c → A.WO (zero , c , e)) (inject₁ e)
          (λ c → reflexive (≡.cong (λ Pm → proj₂ (proj₂ Pm) (zero , c , e)) hp))

  Zpart : ∀ i (e : Fin D) →
          A.tZ (i , zero , inject₁ e) ≈ (μ₀ n (ℕ.suc D) * (Σ[< n ] λ j → lin D (M b) (X j) (toℕ e)))
  Zpart i e =
    trans (A.Z-entry i zero (inject₁ e))
    (trans (∑ᶠ-cong n (λ j → *-cong (wA zero i j) (vlin e j)))
    (trans (∑-Σ n (λ j → μ₀ n (ℕ.suc D) * lin D (M b) (X j) (toℕ e)))
           (Σ-*ˡ (μ₀ n (ℕ.suc D)) (λ j → lin D (M b) (X j) (toℕ e)) n)))

  attn-link i e = trans (A.Y-entry i e) (trans (+-cong (Ypart i e) refl) (trans (+-identityʳ _) (Zpart i e)))

  -- the layer itself
  attn-link′ : ∀ i (e : Fin D) →
               ⟦ compile (attnᵗ s isFloatˢ x p) ⟧ ρ (i , e)
               ≈ (μ₀ n (ℕ.suc D) * (Σ[< n ] λ j → lin D (M b) (X j) (toℕ e)))
  attn-link′ i e = trans (reflexive (A.attn-stages (i , e))) (attn-link i e)

------------------------------------------------------------------------
-- A block, row by row

private
  fl = isFloatˢ

  ≡-at : ∀ {X : Carrier} {g g′ : Point} (j : ℕ) → g ≡ g′ → X ≈ g j → X ≈ g′ j
  ≡-at j ≡.refl h = h

  matchOf : ∀ Z (v : St.Valid Z) {m D k} (N : Deep m D k) {θ} → θ ≡ RA.paramsᵈ Z v N → RA.Match Z v N θ
  matchOf Z v N eq = ≡.subst (RA.Match Z v N) (≡.sym eq) (RA.Match-refl Z v N)

-- x + attention, at the parameters attnP b.
resAttn-link : ∀ {n D : ℕ} {Γ : Cx} (x : Tm Γ (Batch n D s)) (p : Tm Γ (Params D 1 (ℕ.suc D) s))
               (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) (X : Tuple) → (∀ i j → ⟦ compile x ⟧ ρ (i , j) ≈ X (toℕ i) (toℕ j)) →
               (b : Block D) → ⟦ compile p ⟧ ρ ≡ attnP b → ∀ i e →
               ⟦ compile (fwd (NT.residual s fl (attention s fl n D 1 (ℕ.suc D))) x p) ⟧ ρ (i , e)
               ≈ attnᵖ (μ₀ n (ℕ.suc D)) n b X (toℕ i) (toℕ e)
resAttn-link {n} {D} {Γ} x p ρ X hX b hp i e =
  trans (TE.residual-entry (attention s fl n D 1 (ℕ.suc D)) x p ρ (i , e))
        (+-cong (hX i e)
                (AttnLink.attn-link′ {n} {D} {Γ ▸ (Batch n D s × Params D 1 (ℕ.suc D) s)} (fst (var here)) (snd (var here)) (ρ , (⟦ compile x ⟧ ρ , ⟦ compile p ⟧ ρ))
                                     X hX b hp i e))

-- x + ffn, at the parameters of the padded network.
resFFN-link : ∀ {n D : ℕ} {Γ : Cx} w (N₀ : Deep D 1 D) (U : Tm Γ (Batch n D s))
              (p : Tm Γ (Par (NT.ffn s fl n D w))) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) (Y : Tuple) →
              (∀ i j → ⟦ compile U ⟧ ρ (i , j) ≈ Y (toℕ i) (toℕ j)) →
              ⟦ compile p ⟧ ρ ≡ RA.paramsᵈ (ι n) (vN n) (padFF w N₀) → ∀ i e →
              ⟦ compile (fwd (NT.residual s fl (NT.ffn s fl n D w)) U p) ⟧ ρ (i , e)
              ≈ (Y (toℕ i) (toℕ e) + ⟦ padFF w N₀ ⟧ᵈ (Y (toℕ i)) (toℕ e))
resFFN-link {n} {D} {Γ} w N₀ U p ρ Y hU hp i e =
  trans (TE.residual-entry (NT.ffn s fl n D w) U p ρ (i , e))
        (+-cong (hU i e)
                (≡-at (toℕ e) (⟦⟧ᵈ⟨relu⟩ (padFF w N₀) (Y (toℕ i)))
                   (RA.fwd-link (ι n) (vN n) (padFF w N₀) {Γ ▸ (Batch n D s × Par (NT.ffn s fl n D w))} (fst (var here)) (snd (var here))
                      (ρ , (⟦ compile U ⟧ ρ , ⟦ compile p ⟧ ρ)) i (Y (toℕ i)) (λ j → hU i j)
                      (matchOf (ι n) (vN n) (padFF w N₀) hp) e)))

------------------------------------------------------------------------
-- Blocks and L blocks

blockP : ∀ n {D} w → Block D → ⟦ Par (NT.block s fl n D 1 (ℕ.suc D) w) ⟧ₒ
blockP n w b = attnP b , RA.paramsᵈ (ι n) (vN n) (padFF w (ffnᴮ b))

blocksP : ∀ n {D} w (net : TNet D) → ⟦ Par (NT.blocks s fl (length net) n D 1 (ℕ.suc D) w) ⟧ₒ
blocksP n w []       = lift tt
blocksP n w (b ∷ bs) = blockP n w b , blocksP n w bs

block-link : ∀ {n D : ℕ} {Γ : Cx} w (b : Block D) (x : Tm Γ (Batch n D s))
             (p : Tm Γ (Par (NT.block s fl n D 1 (ℕ.suc D) w))) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) (X : Tuple) →
             (∀ i j → ⟦ compile x ⟧ ρ (i , j) ≈ X (toℕ i) (toℕ j)) →
             ⟦ compile p ⟧ ρ ≡ blockP n w b → ∀ i e →
             ⟦ compile (fwd (NT.block s fl n D 1 (ℕ.suc D) w) x p) ⟧ ρ (i , e)
             ≈ ⟦ padBlock w b ⟧ᵇ (μ₀ n (ℕ.suc D)) n X (toℕ i) (toℕ e)
block-link {n} {D} w b x p ρ X hX hp =
  resFFN-link w (ffnᴮ b) (fwd (NT.residual s fl (attention s fl n D 1 (ℕ.suc D))) x (fst p)) (snd p) ρ
    (attnᵖ (μ₀ n (ℕ.suc D)) n b X)
    (resAttn-link x (fst p) ρ X hX b (≡.cong proj₁ hp))
    (≡.cong proj₂ hp)

blocks-link : ∀ {n D : ℕ} {Γ : Cx} w (net : TNet D) (x : Tm Γ (Batch n D s))
              (p : Tm Γ (Par (NT.blocks s fl (length net) n D 1 (ℕ.suc D) w))) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) (X : Tuple) →
              (∀ i j → ⟦ compile x ⟧ ρ (i , j) ≈ X (toℕ i) (toℕ j)) →
              ⟦ compile p ⟧ ρ ≡ blocksP n w net → ∀ i e →
              ⟦ compile (fwd (NT.blocks s fl (length net) n D 1 (ℕ.suc D) w) x p) ⟧ ρ (i , e)
              ≈ ⟦ padNet w net ⟧ᵗ (μ₀ n (ℕ.suc D)) n X (toℕ i) (toℕ e)
blocks-link w []        x p ρ X hX hp i e = hX i e
blocks-link {n} {D} w (b ∷ net) x p ρ X hX hp =
  blocks-link w net (fwd (NT.block s fl n D 1 (ℕ.suc D) w) x (fst p)) (snd p) ρ
    (⟦ padBlock w b ⟧ᵇ (μ₀ n (ℕ.suc D)) n X)
    (block-link w b x (fst p) ρ X hX (≡.cong proj₁ hp))
    (≡.cong proj₂ hp)

------------------------------------------------------------------------
-- The compiled models

compiled-link : ∀ n D w (net : TNet D) (X : Tuple) (i : Fin n) (e : Fin D) →
                ⟦ model (NT.blocks s fl (length net) n D 1 (ℕ.suc D) w) ⟧ (fromTuple n D X , blocksP n w net) (i , e)
                ≈ ⟦ padNet w net ⟧ᵗ (μ₀ n (ℕ.suc D)) n X (toℕ i) (toℕ e)
compiled-link n D w net X i e =
  blocks-link w net (var (there here)) (var here) _ X (λ _ _ → refl) ≡.refl i e

-- UAT.Transformer.Equivariant for the compiled models: the blocks of
-- NN.Transformer, one hidden width w for all of them, W_Q = W_K = 0.
transformer-equivariant-nn :
  ∀ n d₀ d₁ (l u : Point) (f : Tuple → Tuple) → Equivariant n d₁ f → IsUCᵗ n d₀ d₁ l u f → ∀ m →
  Σ[ D ∈ ℕ ] Σ[ L′ ∈ ℕ ] Σ[ w ∈ ℕ ] Σ[ θ ∈ ⟦ Par (NT.blocks s fl L′ n D 1 (ℕ.suc D) w) ⟧ₒ ] (d₀ ℕ.+ d₁ ℕ.≤ D) ∧
    (∀ X → _∈ᵀ[_,_] {n} {d₀} X l u → ∀ (i : Fin n) (e : Fin D) c → c ℕ.< d₁ → toℕ e ≡ d₀ ℕ.+ c →
     ∣ ⟦ model (NT.blocks s fl L′ n D 1 (ℕ.suc D) w) ⟧ (fromTuple n D (padᵗ d₀ X) , θ) (i , e)
       - f X (toℕ i) c ∣ ≤ 1/[1+ m ])
transformer-equivariant-nn n d₀ d₁ l u f eqv uc m =
  D , length net , wmax net , blocksP n (wmax net) net , proj₁ (proj₂ (proj₂ r)) , λ X X∈ i e c c<d₁ e≡ →
    ∣∣≤-resp-≈ (+-cong (sym (val X i e c e≡)) refl)
      (proj₂ (proj₂ (proj₂ r)) (μ₀ n (ℕ.suc D)) (Mean-μ₀ n (ℕ.suc D) i) X X∈ (toℕ i) (toℕ<n i) c c<d₁)
  where
  r = relu-transformer-equivariant isArchimedean n d₀ d₁ l u f eqv uc m
  D = proj₁ r
  net = proj₁ (proj₂ r)

  val : ∀ X (i : Fin n) (e : Fin D) c → toℕ e ≡ d₀ ℕ.+ c →
        ⟦ model (NT.blocks s fl (length net) n D 1 (ℕ.suc D) (wmax net)) ⟧
          (fromTuple n D (padᵗ d₀ X) , blocksP n (wmax net) net) (i , e)
        ≈ ⟦ net ⟧ᵗ (μ₀ n (ℕ.suc D)) n (padᵗ d₀ X) (toℕ i) (d₀ ℕ.+ c)
  val X i e c e≡ =
    trans (compiled-link n D (wmax net) net (padᵗ d₀ X) i e)
    (trans (padNet-≈ (wmax net) net ℕP.≤-refl (μ₀ n (ℕ.suc D)) n (λ _ _ _ → refl) (toℕ i) (toℕ<n i) (toℕ e))
           (reflexive (≡.cong (⟦ net ⟧ᵗ (μ₀ n (ℕ.suc D)) n (padᵗ d₀ X) (toℕ i)) e≡)))

------------------------------------------------------------------------
-- With a positional encoding

private
  rd : ∀ Z (q : P Z) → ⟦ idᵃ Z ⟧ᵃ q ≡ q
  rd Z q = ≡.trans (⟦⟧-fromⁱ (idⁱ Z) q) (⟦⟧-id Z q)

posEnc-entry : ∀ {Γ n d} (x : Tm Γ (Batch n d s)) (p : Tm Γ (Batch n d s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) q →
               ⟦ compile (fwd (NT.posEnc s fl n d) x p) ⟧ ρ q ≈ (⟦ compile x ⟧ ρ q + ⟦ compile p ⟧ ρ q)
posEnc-entry {n = n} {d} x p ρ q =
  reflexive (≡.cong₂ (λ a b → ⟦ compile x ⟧ ρ a + ⟦ compile p ⟧ ρ b) (rd (ι n ⊗ ι d) q) (rd (ι n ⊗ ι d) q))

-- The one-hot positions in the coordinates d₀ … d₀ + n − 1.
posP : ∀ n D d₀ → ⟦ Batch n D s ⟧ₒ
posP n D d₀ (i , e) = pick d₀ (λ _ → 0#) (λ k → δ (toℕ i) k) (toℕ e)

-- The padded tokens plus the positions are the padded tokens with
-- positions (UAT.Transformer.Positional.posEnc).
padPos : ∀ n d₀ (X : Tuple) i → i ℕ.< n → ∀ e →
         (padᵗ d₀ X i e + pick d₀ (λ _ → 0#) (λ k → δ i k) e) ≈ padᵗ (d₀ ℕ.+ n) (posEncᵖ d₀ X) i e
padPos n d₀ X i i<n e = Sum.[ lt , ge ]′ (ℕP.<-≤-connex e d₀)
  where
  lt : e ℕ.< d₀ → _
  lt e<d₀ =
    trans (+-cong (≡⇒≈′ (padᵗ-< d₀ X i e e<d₀)) (≡⇒≈′ (pick-< d₀ (λ _ → 0#) (λ k → δ i k) e e<d₀)))
    (trans (+-identityʳ _)
           (sym (trans (≡⇒≈′ (pick-< (d₀ ℕ.+ n) (posEncᵖ d₀ X i) (λ _ → 0#) e (ℕP.<-≤-trans e<d₀ (ℕP.m≤m+n d₀ n))))
                       (≡⇒≈′ (pick-< d₀ (X i) (λ k → δ i k) e e<d₀)))))

  ge′ : ∀ t → (padᵗ d₀ X i (d₀ ℕ.+ t) + pick d₀ (λ _ → 0#) (λ k → δ i k) (d₀ ℕ.+ t))
              ≈ padᵗ (d₀ ℕ.+ n) (posEncᵖ d₀ X) i (d₀ ℕ.+ t)
  ge′ t =
    trans (+-cong (≡⇒≈′ (padᵗ-≥ d₀ X i t)) (≡⇒≈′ (pick-+ d₀ (λ _ → 0#) (λ k → δ i k) t)))
    (trans (+-identityˡ _) (Sum.[ inside , outside ]′ (ℕP.<-≤-connex t n)))
    where
    inside : t ℕ.< n → δ i t ≈ padᵗ (d₀ ℕ.+ n) (posEncᵖ d₀ X) i (d₀ ℕ.+ t)
    inside t<n =
      sym (trans (≡⇒≈′ (pick-< (d₀ ℕ.+ n) (posEncᵖ d₀ X i) (λ _ → 0#) (d₀ ℕ.+ t) (ℕP.+-monoʳ-< d₀ t<n)))
                 (≡⇒≈′ (pick-+ d₀ (X i) (λ k → δ i k) t)))
    outside : n ℕ.≤ t → δ i t ≈ padᵗ (d₀ ℕ.+ n) (posEncᵖ d₀ X) i (d₀ ℕ.+ t)
    outside n≤t =
      trans (δ-≢ (λ i≡t → ℕP.<-irrefl i≡t (ℕP.<-≤-trans i<n n≤t)))
            (sym (trans (≡⇒≈′ (pick-≥ (d₀ ℕ.+ n) (posEncᵖ d₀ X i) (λ _ → 0#) (d₀ ℕ.+ t) (ℕP.+-monoʳ-≤ d₀ n≤t))) refl))

  ge : d₀ ℕ.≤ e → _
  ge d₀≤e =
    ≡.subst (λ q → (padᵗ d₀ X i q + pick d₀ (λ _ → 0#) (λ k → δ i k) q) ≈ padᵗ (d₀ ℕ.+ n) (posEncᵖ d₀ X) i q)
            (ℕP.m+[n∸m]≡n d₀≤e) (ge′ (e ℕ.∸ d₀))

transformer-link′ : ∀ {n D : ℕ} {Γ : Cx} w (net : TNet D) (x : Tm Γ (Batch n D s))
                    (p : Tm Γ (Par (NT.transformer s fl (length net) n D 1 (ℕ.suc D) w)))
                    (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) (X : Tuple) d₀ →
                    (∀ i j → ⟦ compile x ⟧ ρ (i , j) ≈ padᵗ d₀ X (toℕ i) (toℕ j)) →
                    ⟦ compile p ⟧ ρ ≡ (posP n D d₀ , blocksP n w net) → ∀ i e →
                    ⟦ compile (fwd (NT.transformer s fl (length net) n D 1 (ℕ.suc D) w) x p) ⟧ ρ (i , e)
                    ≈ ⟦ padNet w net ⟧ᵗ (μ₀ n (ℕ.suc D)) n (padᵗ (d₀ ℕ.+ n) (posEncᵖ d₀ X)) (toℕ i) (toℕ e)
transformer-link′ {n} {D} w net x p ρ X d₀ hX hp =
  blocks-link w net (fwd (NT.posEnc s fl n D) x (fst p)) (snd p) ρ (padᵗ (d₀ ℕ.+ n) (posEncᵖ d₀ X))
    (λ i j → trans (posEnc-entry x (fst p) ρ (i , j))
             (trans (+-cong (hX i j) (reflexive (≡.cong (λ Pm → proj₁ Pm (i , j)) hp)))
                    (padPos n d₀ X (toℕ i) (toℕ<n i) (toℕ j))))
    (≡.cong proj₂ hp)

transformer-link : ∀ n D w (net : TNet D) (X : Tuple) d₀ (i : Fin n) (e : Fin D) →
                   ⟦ model (NT.transformer s fl (length net) n D 1 (ℕ.suc D) w) ⟧
                     (fromTuple n D (padᵗ d₀ X) , (posP n D d₀ , blocksP n w net)) (i , e)
                   ≈ ⟦ padNet w net ⟧ᵗ (μ₀ n (ℕ.suc D)) n (padᵗ (d₀ ℕ.+ n) (posEncᵖ d₀ X)) (toℕ i) (toℕ e)
transformer-link n D w net X d₀ i e =
  transformer-link′ w net (var (there here)) (var here) _ X d₀ (λ _ _ → refl) ≡.refl i e

-- UAT.Transformer.Positional for the compiled models: NN.Transformer's
-- transformer, the encoding adding the one-hot positions.
transformer-pos-nn :
  ∀ n d₀ d₁ (l u : Point) (Fn : Tuple → Tuple) → (∀ e → e ℕ.< d₀ → l e ≤ u e) →
  IsUCᵗ n d₀ d₁ l u Fn → ∀ m →
  Σ[ D ∈ ℕ ] Σ[ L′ ∈ ℕ ] Σ[ w ∈ ℕ ] Σ[ θ ∈ ⟦ Par (NT.transformer s fl L′ n D 1 (ℕ.suc D) w) ⟧ₒ ] ((d₀ ℕ.+ n) ℕ.+ d₁ ℕ.≤ D) ∧
    (∀ X → _∈ᵀ[_,_] {n} {d₀} X l u → ∀ (i : Fin n) (e : Fin D) c → c ℕ.< d₁ →
     toℕ e ≡ (d₀ ℕ.+ n) ℕ.+ c →
     ∣ ⟦ model (NT.transformer s fl L′ n D 1 (ℕ.suc D) w) ⟧ (fromTuple n D (padᵗ d₀ X) , θ) (i , e)
       - Fn X (toℕ i) c ∣ ≤ 1/[1+ m ])
transformer-pos-nn n d₀ d₁ l u Fn wf uc m =
  D , length net , wmax net , (posP n D d₀ , blocksP n (wmax net) net) , proj₁ (proj₂ (proj₂ r)) , λ X X∈ i e c c<d₁ e≡ →
    ∣∣≤-resp-≈ (+-cong (sym (val X i e c e≡)) refl)
      (proj₂ (proj₂ (proj₂ r)) (μ₀ n (ℕ.suc D)) (Mean-μ₀ n (ℕ.suc D) i) X X∈ (toℕ i) (toℕ<n i) c c<d₁)
  where
  r = relu-transformer-pos isArchimedean n d₀ d₁ l u Fn wf uc m
  D = proj₁ r
  net = proj₁ (proj₂ r)

  val : ∀ X (i : Fin n) (e : Fin D) c → toℕ e ≡ (d₀ ℕ.+ n) ℕ.+ c →
        ⟦ model (NT.transformer s fl (length net) n D 1 (ℕ.suc D) (wmax net)) ⟧
          (fromTuple n D (padᵗ d₀ X) , (posP n D d₀ , blocksP n (wmax net) net)) (i , e)
        ≈ ⟦ net ⟧ᵗ (μ₀ n (ℕ.suc D)) n (padᵗ (d₀ ℕ.+ n) (posEncᵖ d₀ X)) (toℕ i) ((d₀ ℕ.+ n) ℕ.+ c)
  val X i e c e≡ =
    trans (transformer-link n D (wmax net) net X d₀ i e)
    (trans (padNet-≈ (wmax net) net ℕP.≤-refl (μ₀ n (ℕ.suc D)) n (λ _ _ _ → refl) (toℕ i) (toℕ<n i) (toℕ e))
           (reflexive (≡.cong (⟦ net ⟧ᵗ (μ₀ n (ℕ.suc D)) n (padᵗ (d₀ ℕ.+ n) (posEncᵖ d₀ X)) (toℕ i)) e≡)))
