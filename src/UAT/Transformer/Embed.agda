{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Deep networks as transformers (UAT.md, phase 6, step 2).
--
-- A Deep network N : Deep m (1 + D′) n, applied to each token, is D blocks
-- with no attention: each hidden layer is one feed-forward block that
-- writes its ReLU outputs into the next fresh coordinates (the frontier
-- o), reading the previous layer's block; the output layer is merged
-- into the last block, which writes N's n outputs at q, …, q + n − 1.
--
--   embed D G o q N    the blocks, for a first layer that reads the token
--                      through the affine map G : Aᴰ → Aᵐ
--   fin o N            the frontier after the hidden layers
--   Emb n o f q y z v  the token y became z: unchanged below o and from f
--                      on, except at q, …, q + n − 1, where it is v
--   embed-spec         if the coordinates from o on and the coordinates
--                      q, …, q + n − 1 hold 0, and fin o N ≤ D, and the
--                      output block q does not meet the hidden layers
--                      (q + n ≤ o or fin o N ≤ q): the token after the
--                      blocks is Emb n o (fin o N) q with v = ⟦ N ⟧ (G y)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Transformer.Embed
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_)
open import Data.Sum.Base as Sum using (_⊎_; inj₁; inj₂; [_,_])
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F

open import UAT.Base F L using (Point; Tuple)
open import UAT.Net.Deep F L
  using (Deep; Affine; out; hid; aff; aff-cong; ⟦_⟧ᵈ; ⟦⟧ᵈ-cong; _∘ᵃ_; aff-∘; relu-cong)
open import UAT.Net.Shallow F L using (relu)
open import UAT.Net.Transformer F L
open import UAT.Transformer.Layout F L

------------------------------------------------------------------------
-- The blocks

-- The frontier after the hidden layers.
fin : ∀ {m n D′} → ℕ → Deep m (suc D′) n → ℕ
fin o (hid A (out B))             = o
fin o (hid {k = k} A (hid A′ N′)) = fin (o ℕ.+ k) (hid A′ N′)

fin-≥ : ∀ {m n D′} o (N : Deep m (suc D′) n) → o ℕ.≤ fin o N
fin-≥ o (hid A (out B))             = ℕP.≤-refl
fin-≥ o (hid {k = k} A (hid A′ N′)) = ℕP.≤-trans (ℕP.m≤m+n o k) (fin-≥ (o ℕ.+ k) (hid A′ N′))

embed : ∀ {m n D′} D → Affine D m → ℕ → ℕ → Deep m (suc D′) n → TNet D
embed D G o q (hid {n = n} A (out B)) = wblock n q (hid (A ∘ᵃ G) (out B)) ∷ []
embed D G o q (hid {k = k} A (hid A′ N′)) =
  wblock k o (hid (A ∘ᵃ G) (out (idAff k))) ∷ embed D (Sel D k o) (o ℕ.+ k) q (hid A′ N′)

------------------------------------------------------------------------
-- What they do to a token

record Emb (n o f q : ℕ) (y z v : Point) : Set (a ⊔ˡ ℓ) where
  field
    below : ∀ e → e ℕ.< o → Off q n e → z e ≈ y e
    above : ∀ e → f ℕ.≤ e → Off q n e → z e ≈ y e
    out′  : ∀ j → j ℕ.< n → z (q ℕ.+ j) ≈ v j

embed-spec : ∀ {m n D′} D (G : Affine D m) o q (N : Deep m (suc D′) n) μ nn (X : Tuple) i →
             fin o N ℕ.≤ D → (q ℕ.+ n ℕ.≤ o ⊎ fin o N ℕ.≤ q) →
             Fresh o (X i) → (∀ j → j ℕ.< n → X i (q ℕ.+ j) ≈ 0#) →
             Emb n o (fin o N) q (X i) (⟦ embed D G o q N ⟧ᵗ μ nn X i) (⟦ N ⟧ᵈ (aff G (X i)))
embed-spec {n = n} D G o q (hid A (out B)) μ nn X i fin≤D dj fr zq = record
  { below = λ e _ off → wblock-miss n q Nw μ nn X i e off
  ; above = λ e _ off → wblock-miss n q Nw μ nn X i e off
  ; out′  = λ j j<n → trans (wblock-hit n q Nw μ nn X i j j<n (zq j j<n))
                            (aff-cong B (λ t _ → relu-cong (aff-∘ A G (X i) t)) j)
  }
  where Nw = hid (A ∘ᵃ G) (out B)
embed-spec {n = n} D G o q (hid {k = k} A (hid A′ N′)) μ nn X i fin≤D dj fr zq = record
  { below = λ e e<o off → trans (IH.below e (ℕP.≤-trans e<o (ℕP.m≤m+n o k)) off) (miss1 e (below⇒Off k e<o))
  ; above = λ e f≤e off → trans (IH.above e f≤e off)
                                (miss1 e (beyond⇒Off k (ℕP.≤-trans (fin-≥ (o ℕ.+ k) (hid A′ N′)) f≤e)))
  ; out′  = λ j j<n → trans (IH.out′ j j<n) (⟦⟧ᵈ-cong (hid A′ N′) (λ t t<k → sel t t<k) j)
  }
  where
  N₁ = hid (A ∘ᵃ G) (out (idAff k))
  b  = wblock k o N₁
  X¹ = ⟦ b ⟧ᵇ μ nn X
  R = hid A′ N′
  f = fin (o ℕ.+ k) R

  o+k≤D : o ℕ.+ k ℕ.≤ D
  o+k≤D = ℕP.≤-trans (fin-≥ (o ℕ.+ k) R) fin≤D

  miss1 : ∀ e → Off o k e → X¹ i e ≈ X i e
  miss1 e off = wblock-miss k o N₁ μ nn X i e off

  hit1 : ∀ t → t ℕ.< k → X¹ i (o ℕ.+ t) ≈ relu (aff (A ∘ᵃ G) (X i) t)
  hit1 t t<k = trans (wblock-hit k o N₁ μ nn X i t t<k (fr (o ℕ.+ t) (ℕP.m≤m+n o t)))
                     (aff-id k (λ u → relu (aff (A ∘ᵃ G) (X i) u)) t t<k)

  fr¹ : Fresh (o ℕ.+ k) (X¹ i)
  fr¹ e o+k≤e = trans (miss1 e (beyond⇒Off k o+k≤e)) (fr e (ℕP.≤-trans (ℕP.m≤m+n o k) o+k≤e))

  off-q : ∀ j → j ℕ.< n → Off o k (q ℕ.+ j)
  off-q j j<n =
    [ (λ q+n≤o → below⇒Off k (ℕP.<-≤-trans (ℕP.+-monoʳ-< q j<n) q+n≤o))
    , (λ f≤q → beyond⇒Off k (ℕP.≤-trans (ℕP.≤-trans (fin-≥ (o ℕ.+ k) R) f≤q) (ℕP.m≤m+n q j)))
    ] dj

  zq¹ : ∀ j → j ℕ.< n → X¹ i (q ℕ.+ j) ≈ 0#
  zq¹ j j<n = trans (miss1 (q ℕ.+ j) (off-q j j<n)) (zq j j<n)

  dj¹ : q ℕ.+ n ℕ.≤ o ℕ.+ k ⊎ f ℕ.≤ q
  dj¹ = Sum.map (λ q+n≤o → ℕP.≤-trans q+n≤o (ℕP.m≤m+n o k)) (λ f≤q → f≤q) dj

  module IH = Emb (embed-spec D (Sel D k o) (o ℕ.+ k) q R μ nn X¹ i fin≤D dj¹ fr¹ zq¹)

  sel : ∀ t → t ℕ.< k → aff (Sel D k o) (X¹ i) t ≈ relu (aff A (aff G (X i)) t)
  sel t t<k = trans (aff-Sel o+k≤D (X¹ i) t t<k)
              (trans (hit1 t t<k) (relu-cong (aff-∘ A G (X i) t)))
