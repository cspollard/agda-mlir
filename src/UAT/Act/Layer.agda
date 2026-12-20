{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Replacing ReLU units by shallow σ-networks, layer by layer
-- (UAT.md, phase 7, step 2).
--
-- Fix a one-dimensional shallow σ-network S, with ap t = ⟦ S ⟧ˢ 1 σ t.
-- A ReLU network N is turned into the σ-network tr P N, of the same
-- depth, that computes N with every relu replaced by ap:
--
--   ⟦ tr P N ⟧ᵈ⟨ σ ⟩ u  ≈  ⟦ N ⟧ᵈ⟨ ap ⟩ (aff P u)        (tr-sem)
--
-- where P : Affine p k is a pending affine map from the inputs u of the
-- σ-network to the inputs of N.  The recursion (UAT.md): a hidden layer
-- B of N, composed with P, feeds each of its k′ units into the h
-- hidden σ-units of S (expand, k′·h units, the blocks one after the
-- other); the sum c₀ + Σᵢ cᵢ · (unit i) that makes ap is the pending
-- map for the rest of N (collect, block-diagonal), which merges into
-- the next layer.  So the depth is unchanged and the width is
-- multiplied by h.  The blocks are built by recursion on k′ with
-- UAT.Net.Deep's stack and diagAff, so no index arithmetic (division
-- and remainder) is needed.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module UAT.Act.Layer
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-*ˡ)

open import UAT.Base F L using (Point)
open import UAT.Family using (pick; pick-map)
open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩; Cong)
open import UAT.Net.Shallow F L using (Shallow; ⟦_⟧ˢ)
open import UAT.Net.Deep F L
  using (Affine; aff; aff-cong; Deep; out; hid; _≋[_]_; stack; aff-stack; diagAff; aff-diag; _∘ᵃ_; aff-∘)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

≡⇒≈ : ∀ {x y} → x ≡ y → x ≈ y
≡⇒≈ ≡.refl = refl

------------------------------------------------------------------------
-- Congruence of the σ-semantics

⟦⟧ᵈ⟨⟩-cong : ∀ {τ} → Cong τ → ∀ {m D n} (N : Deep m D n) {x y} → x ≋[ m ] y →
             ∀ j → ⟦ N ⟧ᵈ⟨ τ ⟩ x j ≈ ⟦ N ⟧ᵈ⟨ τ ⟩ y j
⟦⟧ᵈ⟨⟩-cong cτ (out A)   e j = aff-cong A e j
⟦⟧ᵈ⟨⟩-cong cτ (hid A N) e j = ⟦⟧ᵈ⟨⟩-cong cτ N (λ i _ → cτ (aff-cong A e i)) j

module _ (σ : Op₁ A) (cσ : Cong σ) (S : Shallow) where

  open Shallow S renaming (h to ah; w to aw; b to ab; c to ac; c₀ to ac0)

  -- The one-dimensional network, as a function.
  ap : A → A
  ap t = ⟦ S ⟧ˢ 1 σ (λ _ → t)

  ap-cong : Cong ap
  ap-cong e = +-cong refl
    (Σ-cong< ah (λ j _ → *-cong refl (cσ (+-cong (+-cong refl (*-cong refl e)) refl))))

  ----------------------------------------------------------------------
  -- The units of one relu unit

  -- Row j of A through the units of S: unit i computes aw i 0 · (A x j) + ab i.
  unit : ∀ {p k} → Affine p k → ℕ → Affine p ah
  unit A j = record
    { W = λ i q → aw i 0 * Affine.W A j q
    ; b = λ i → (aw i 0 * Affine.b A j) + ab i
    }

  aff-unit : ∀ {p k} (A : Affine p k) j y i →
             aff (unit A j) y i ≈ ((aw i 0 * aff A y j) + ab i)
  aff-unit {p} A j y i =
    trans (+-cong (trans (Σ-cong p (λ q → *-assoc (aw i 0) (Affine.W A j q) (y q)))
                         (Σ-*ˡ (aw i 0) (λ q → Affine.W A j q * y q) p))
                  refl)
          (solve 4 (λ c s b ab → c :* s :+ (c :* b :+ ab) := c :* (s :+ b) :+ ab)
                   refl (aw i 0) (Σ[< p ] (λ q → Affine.W A j q * y q)) (Affine.b A j) (ab i))

  -- k blocks of units, one after the other.
  blk : ∀ {p} k → (ℕ → Affine p ah) → Affine p (k ℕ.* ah)
  blk zero    U = record { W = λ _ _ → 0# ; b = λ _ → 0# }
  blk (suc k) U = stack (U 0) (blk k (λ j → U (suc j)))

  expand : ∀ {p k} → Affine p k → Affine p (k ℕ.* ah)
  expand {k = k} A = blk k (unit A)

  -- The sums c₀ + Σᵢ cᵢ · (unit i), block-diagonally.
  single : Affine ah 1
  single = record { W = λ _ i → ac i ; b = λ _ → ac0 }

  collect : ∀ k → Affine (k ℕ.* ah) k
  collect zero    = record { W = λ _ _ → 0# ; b = λ _ → 0# }
  collect (suc k) = diagAff single (collect k)

  -- Collecting the units of the blocks gives ap of each block's input.
  collect-blk : ∀ {p} k (U : ℕ → Affine p ah) (y : Point) (t : ℕ → A) →
                (∀ j i → j ℕ.< k → i ℕ.< ah → aff (U j) y i ≈ ((aw i 0 * t j) + ab i)) →
                ∀ j → j ℕ.< k → aff (collect k) (λ q → σ (aff (blk k U) y q)) j ≈ ap (t j)
  collect-blk zero    U y t h j ()
  collect-blk (suc k) U y t h j j<sk =
    trans (aff-cong (collect (suc k)) (λ q _ → u≋ q) j)
    (trans (aff-diag single (collect k) y₁ y₂ j) (fin j j<sk))
    where
    U′ : ℕ → Affine _ ah
    U′ j = U (suc j)

    y₁ y₂ : Point
    y₁ i = σ (aff (U 0) y i)
    y₂ q = σ (aff (blk k U′) y q)

    u≋ : ∀ q → σ (aff (blk (suc k) U) y q) ≈ pick ah y₁ y₂ q
    u≋ q = ≡⇒≈ (≡.trans (≡.cong σ (aff-stack (U 0) (blk k U′) y q))
                        (pick-map σ ah (aff (U 0) y) (aff (blk k U′) y) q))

    fin : ∀ j → j ℕ.< suc k → pick 1 (aff single y₁) (aff (collect k) y₂) j ≈ ap (t j)
    fin zero    _ =
      trans (+-comm _ _)
            (+-cong refl (Σ-cong< ah (λ i i<ah → *-cong refl
              (cσ (trans (h 0 i (s≤s ℕ.z≤n) i<ah) (+-cong (sym (+-identityˡ _)) refl))))))
    fin (suc j) (s≤s j<k) =
      collect-blk k U′ y (λ j → t (suc j)) (λ j i j<k i<ah → h (suc j) i (s≤s j<k) i<ah) j j<k

  ----------------------------------------------------------------------
  -- The transformation

  tr : ∀ {p k D n} → Affine p k → Deep k D n → Deep p D n
  tr P (out B)            = out (B ∘ᵃ P)
  tr P (hid {k = k′} B N) = hid (expand (B ∘ᵃ P)) (tr (collect k′) N)

  tr-sem : ∀ {p k D n} (P : Affine p k) (N : Deep k D n) u j →
           ⟦ tr P N ⟧ᵈ⟨ σ ⟩ u j ≈ ⟦ N ⟧ᵈ⟨ ap ⟩ (aff P u) j
  tr-sem P (out B) u j = aff-∘ B P u j
  tr-sem P (hid {k = k′} B N) u j =
    trans (tr-sem (collect k′) N (λ q → σ (aff (expand (B ∘ᵃ P)) u q)) j)
          (⟦⟧ᵈ⟨⟩-cong ap-cong N (λ i i<k′ →
            trans (collect-blk k′ (unit (B ∘ᵃ P)) u (aff (B ∘ᵃ P) u)
                               (λ j i _ _ → aff-unit (B ∘ᵃ P) j u i) i i<k′)
                  (ap-cong (aff-∘ B P u i))) j)
