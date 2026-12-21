{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Transformers with mean-pooling attention (UAT.md, phase 6, step 1), as
-- mathematical objects.
--
-- A token is a point of Aᴰ (a family ℕ → A), a sequence of n tokens a
-- Tuple.  A block is a residual attention and then a residual one-hidden-
-- layer ReLU network on each token:
--
--   Block D          M, the attention matrix (V and O folded into one
--                    D × D matrix), and FF : Deep D 1 D, the feed-forward
--                    network
--   attn μ n b X     x_i ↦ x_i + μ · Σⱼ<n M x_j
--   ffn b X          x_i ↦ x_i + F x_i
--   ⟦ b ⟧ᵇ μ n X    ffn b (attn μ n b X)
--   TNet D           a list of blocks, applied first to last
--   ⟦ net ⟧ᵗ μ n X   the tokens after the blocks
--
-- μ is the weight of the attention.  Attention with W_Q = W_K = 0 has
-- every score 0, so every softmax weight is the same μ, and they sum to 1:
-- n·μ ≈ 1 (Mean n μ).  The semantics is stated for any such μ.
--
--   ffnBlock F, attnBlock M   a block with M = 0, and one with F = 0
--   ⟦ffnBlock⟧, ⟦attnBlock⟧   what they compute
--   ⟦⟧ᵗ-equivariant           permuting the tokens permutes the result
--                             (UAT.Series.Σ-perm)
--   ⟦++⟧                      blocks in sequence compose
--   padᵗ d₀ X, projᵗ d₀ Y     the first d₀ coordinates of a token, zeros
--                             after; and the d coordinates from d₀ on
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Net.Transformer
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-zero)
open import Upstream.Series.Base F L using (Σ-0*)

open import UAT.Base F L using (Point; Tuple; IsPerm)
open import UAT.Family using (pick)
open import UAT.Net.Deep F L using (Deep; Affine; out; hid; aff; ⟦_⟧ᵈ; ⟦⟧ᵈ-cong)
open import UAT.Series F L using (Σ-perm)

------------------------------------------------------------------------
-- Equality of tokens and of tuples

_≈ᵖ_ : Point → Point → Set _
x ≈ᵖ y = ∀ e → x e ≈ y e

-- Tuples equal on the first n tokens.
_≈ᵗ[_]_ : Tuple → ℕ → Tuple → Set _
X ≈ᵗ[ n ] Y = ∀ i → i ℕ.< n → X i ≈ᵖ Y i

------------------------------------------------------------------------
-- Blocks and networks

-- M x e = Σ_{c<D} M e c · x c
lin : ℕ → (ℕ → ℕ → A) → Point → Point
lin D M x e = Σ[< D ] λ c → M e c * x c

lin-cong : ∀ D M {x y} → x ≈ᵖ y → ∀ e → lin D M x e ≈ lin D M y e
lin-cong D M x≈ e = Σ-cong D (λ c → *-cong refl (x≈ c))

record Block (D : ℕ) : Set a where
  field
    M  : ℕ → ℕ → A
    FF : Deep D 1 D

open Block using (M)
  renaming (FF to ffnᴮ)

TNet : ℕ → Set a
TNet D = List (Block D)

attn : ∀ {D} → A → ℕ → Block D → Tuple → Tuple
attn {D} μ n b X i e = X i e + (μ * (Σ[< n ] λ j → lin D (M b) (X j) e))

ffn : ∀ {D} → Block D → Tuple → Tuple
ffn b X i e = X i e + ⟦ ffnᴮ b ⟧ᵈ (X i) e

⟦_⟧ᵇ : ∀ {D} → Block D → A → ℕ → Tuple → Tuple
⟦ b ⟧ᵇ μ n X = ffn b (attn μ n b X)

⟦_⟧ᵗ : ∀ {D} → TNet D → A → ℕ → Tuple → Tuple
⟦ []      ⟧ᵗ μ n X = X
⟦ b ∷ net ⟧ᵗ μ n X = ⟦ net ⟧ᵗ μ n (⟦ b ⟧ᵇ μ n X)

-- μ weights n tokens equally and sums to one.
Mean : ℕ → A → Set _
Mean n μ = (Σ[< n ] λ _ → μ) ≈ 1#

⟦++⟧ : ∀ {D} (n₁ n₂ : TNet D) μ n X → ⟦ n₁ ++ n₂ ⟧ᵗ μ n X ≡ ⟦ n₂ ⟧ᵗ μ n (⟦ n₁ ⟧ᵗ μ n X)
⟦++⟧ []        n₂ μ n X = ≡.refl
⟦++⟧ (b ∷ n₁) n₂ μ n X = ⟦++⟧ n₁ n₂ μ n (⟦ b ⟧ᵇ μ n X)

------------------------------------------------------------------------
-- Blocks with one of the two parts zero

zeroF : ∀ {D} → Deep D 1 D
zeroF = hid {k = 0} (record { W = λ _ _ → 0# ; b = λ _ → 0# }) (out (record { W = λ _ _ → 0# ; b = λ _ → 0# }))

⟦zeroF⟧ : ∀ {D} (y : Point) e → ⟦ zeroF {D} ⟧ᵈ y e ≈ 0#
⟦zeroF⟧ y e = +-identityˡ 0#

-- Only the feed-forward network.
ffnBlock : ∀ {D} → Deep D 1 D → Block D
ffnBlock Fn = record { M = λ _ _ → 0# ; FF = Fn }

-- Only the attention.
attnBlock : ∀ {D} → (ℕ → ℕ → A) → Block D
attnBlock Mx = record { M = Mx ; FF = zeroF }

attn-0 : ∀ {D} (Fn : Deep D 1 D) μ n X i e → attn μ n (ffnBlock Fn) X i e ≈ X i e
attn-0 {D} Fn μ n X i e =
  trans (+-cong refl (trans (*-cong refl (trans (Σ-cong n (λ j → Σ-0* D (X j))) (Σ-zero n))) (zeroʳ μ)))
        (+-identityʳ (X i e))

⟦ffnBlock⟧ : ∀ {D} (Fn : Deep D 1 D) μ n X i e →
             ⟦ ffnBlock Fn ⟧ᵇ μ n X i e ≈ (X i e + ⟦ Fn ⟧ᵈ (X i) e)
⟦ffnBlock⟧ Fn μ n X i e =
  +-cong (attn-0 Fn μ n X i e) (⟦⟧ᵈ-cong Fn (λ c _ → attn-0 Fn μ n X i c) e)

⟦attnBlock⟧ : ∀ {D} (Mx : ℕ → ℕ → A) μ n X i e →
              ⟦ attnBlock {D} Mx ⟧ᵇ μ n X i e ≈ attn μ n (attnBlock {D} Mx) X i e
⟦attnBlock⟧ {D} Mx μ n X i e = trans (+-cong refl (⟦zeroF⟧ {D} (attn μ n (attnBlock {D} Mx) X i) e)) (+-identityʳ _)

------------------------------------------------------------------------
-- Congruence

attn-cong : ∀ {D} μ n (b : Block D) {X Y} → X ≈ᵗ[ n ] Y → X ≈ᵗ[ n ] Y →
            ∀ i → i ℕ.< n → attn μ n b X i ≈ᵖ attn μ n b Y i
attn-cong {D} μ n b {X} {Y} X≈ _ i i<n e =
  +-cong (X≈ i i<n e)
         (*-cong refl (Σ-cong< n (λ j j<n → lin-cong D (M b) (X≈ j j<n) e)))

ffn-cong : ∀ {D} (b : Block D) {X Y} n → X ≈ᵗ[ n ] Y → ffn b X ≈ᵗ[ n ] ffn b Y
ffn-cong b n X≈ i i<n e = +-cong (X≈ i i<n e) (⟦⟧ᵈ-cong (ffnᴮ b) (λ c _ → X≈ i i<n c) e)

⟦⟧ᵇ-cong : ∀ {D} μ n (b : Block D) {X Y} → X ≈ᵗ[ n ] Y → ⟦ b ⟧ᵇ μ n X ≈ᵗ[ n ] ⟦ b ⟧ᵇ μ n Y
⟦⟧ᵇ-cong μ n b X≈ = ffn-cong b n (λ i i<n → attn-cong μ n b X≈ X≈ i i<n)

⟦⟧ᵗ-cong : ∀ {D} (net : TNet D) μ n {X Y} → X ≈ᵗ[ n ] Y → ⟦ net ⟧ᵗ μ n X ≈ᵗ[ n ] ⟦ net ⟧ᵗ μ n Y
⟦⟧ᵗ-cong []        μ n X≈ = X≈
⟦⟧ᵗ-cong (b ∷ net) μ n X≈ = ⟦⟧ᵗ-cong net μ n (⟦⟧ᵇ-cong μ n b X≈)

------------------------------------------------------------------------
-- Equivariance: if the tokens of Y are those of X at π, so are the
-- tokens of every block's output

Perm : ∀ {N} {π : ℕ → ℕ} → IsPerm N π → ℕ → Tuple → Tuple → Set _
Perm {N} {π} p n X Y = ∀ i → i ℕ.< n → Y i ≈ᵖ X (π i)

attn-perm : ∀ {D N π} (p : IsPerm N π) μ (b : Block D) {X Y} → Perm p N X Y →
            Perm p N (attn μ N b X) (attn μ N b Y)
attn-perm {D} {N} {π} p μ b {X} {Y} pr i i<N e =
  +-cong (pr i i<N e)
         (*-cong refl (trans (Σ-cong< N (λ j j<N → lin-cong D (M b) (pr j j<N) e))
                             (Σ-perm p (λ j → lin D (M b) (X j) e))))

ffn-perm : ∀ {D N π} (p : IsPerm N π) (b : Block D) {X Y} → Perm p N X Y →
           Perm p N (ffn b X) (ffn b Y)
ffn-perm p b pr i i<N e = +-cong (pr i i<N e) (⟦⟧ᵈ-cong (ffnᴮ b) (λ c _ → pr i i<N c) e)

⟦⟧ᵇ-perm : ∀ {D N π} (p : IsPerm N π) μ (b : Block D) {X Y} → Perm p N X Y →
           Perm p N (⟦ b ⟧ᵇ μ N X) (⟦ b ⟧ᵇ μ N Y)
⟦⟧ᵇ-perm {N = N} p μ b {X} {Y} pr = ffn-perm p b {attn μ N b X} {attn μ N b Y} (attn-perm p μ b {X} {Y} pr)

⟦⟧ᵗ-perm : ∀ {D N π} (p : IsPerm N π) (net : TNet D) μ {X Y} → Perm p N X Y →
           Perm p N (⟦ net ⟧ᵗ μ N X) (⟦ net ⟧ᵗ μ N Y)
⟦⟧ᵗ-perm p []        μ pr = pr
⟦⟧ᵗ-perm {N = N} p (b ∷ net) μ {X} {Y} pr =
  ⟦⟧ᵗ-perm p net μ {⟦ b ⟧ᵇ μ N X} {⟦ b ⟧ᵇ μ N Y} (⟦⟧ᵇ-perm p μ b {X} {Y} pr)

-- A transformer is equivariant.
⟦⟧ᵗ-equivariant : ∀ {D N π} (p : IsPerm N π) (net : TNet D) μ X i → i ℕ.< N → ∀ e →
                  ⟦ net ⟧ᵗ μ N (λ j → X (π j)) i e ≈ ⟦ net ⟧ᵗ μ N X (π i) e
⟦⟧ᵗ-equivariant {π = π} p net μ X i i<N e =
  ⟦⟧ᵗ-perm p net μ {X} {λ j → X (π j)} (λ j _ _ → refl) i i<N e

------------------------------------------------------------------------
-- Padding and projection

-- The first d₀ coordinates of every token, then zeros.
padᵗ : ℕ → Tuple → Tuple
padᵗ d₀ X i = pick d₀ (X i) (λ _ → 0#)

-- The coordinates d₀, d₀ + 1, … of every token.
projᵗ : ℕ → Tuple → Tuple
projᵗ d₀ Y i c = Y i (d₀ ℕ.+ c)

padᵗ-< : ∀ d₀ X i e → e ℕ.< d₀ → padᵗ d₀ X i e ≡ X i e
padᵗ-< d₀ X i e e<d₀ = pick-< d₀ (X i) (λ _ → 0#) e e<d₀
  where open import UAT.Family using (pick-<)

padᵗ-≥ : ∀ d₀ X i c → padᵗ d₀ X i (d₀ ℕ.+ c) ≡ 0#
padᵗ-≥ d₀ X i c = pick-+ d₀ (X i) (λ _ → 0#) c
  where open import UAT.Family using (pick-+)
