{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The link to the compiler for deep networks, row by row: the proof
-- of UAT.Link.ActDeep, for dense layers over any batch shape Z
-- (PLAN.md §4, "Set, graph and attention models", step 1).
--
-- Given a family of dense layers (a forward pass D, in any context, and
-- initialisers I) whose entries satisfy
--
--   ⟦ D x p ⟧ (z , k) ≈ Σⱼ x(z, j) W(j, k) + b k
--
-- (NN.Stack.Laws.denseᶻ-entry, NN.MLP.Laws.dense-entry), a stack with an
-- activation f between layers computes, at row z, what a Deep network
-- (UAT.Net.Deep) computes at the point of the input's row z:
--
--   rowᵖ z X y        the row z of X has the values of the point y
--   dense-link        one layer, at row z
--   Act.fwd-link      by induction on the network, in any context whose
--                     input has row z ≈ y and whose parameters Match
--
-- UAT.Link.ActDeep is the case Z = ι 1, row 0, D = NN.MLP.denseᵗ, with
-- the same statements as before; UAT.Link.Set and UAT.Link.Graph use
-- the other shapes.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv)

module UAT.Link.ActRows
  {k ℓ ℓ₂} (Rs : Scalar → Semiring k ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (law : LawfulReal Rs ops s ℓ₂) (dlaw : LawfulDeriv law) where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Level using (lift)

open import Syntax.Ty using (Obj)
open import Linear.Index using (Prod; ι; _⊗_; P; idⁱ; ⟦⟧-id)
open import Linear.Index.Affine using (⟦⟧-fromⁱ; idᵃ) renaming (⟦_⟧ᵃ to ⟦_⟧ᴬ)
import Relation.Binary.PropositionalEquality.Core as ≡
open import Signature.Linalg using (Tsr; module Reference)
open import NN.Layer using (Layer; Par; fwd; _▹_; _⊳_)
open import NN.MLP using (Dense)
open import NN.Activation using (actᵗ)
open import NN.Stack using (stackOf)
import NN.Random as Rnd
import Syntax.Free Rnd.LI as FR
open import Surface.Linalg using (Tm; Cx; ⟪_⟫; compile; fst; snd; Body₁; body₁)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ; module Ar)
open LawfulReal law using (isFloatˢ; isOrderedHeytingField)
open LawfulDeriv dlaw using (isLattice)
open Semiring (Rs s) using (Carrier; _≈_; _+_; _*_; reflexive)

F = isOrderedHeytingField
L = isLattice

open IsOrderedHeytingField F
  using (refl; sym; trans; +-cong; *-cong; *-comm)
open import Linear.Sum (Rs s) using (∑ᶠ-cong)
open import Linear.Sum.Base (Semiring.rawSemiring (Rs s)) using (∑ᶠ)

open import UAT.Base F L using (Point)
open import UAT.Net.Deep F L using (Affine; aff; Deep; out; hid)
open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩)
open import UAT.Link.ActMLP Rs ops s law dlaw using (∑-Σ)

------------------------------------------------------------------------
-- The hidden widths and the parameters of a Deep network

widths : ∀ {m D n} → Deep m D n → Vec ℕ D
widths (out A)           = []
widths (hid {k = w} A N) = w ∷ widths N

denseParams : ∀ {m n} → Affine m n → ⟦ Dense m n s ⟧ₒ
denseParams A = (λ { (i , j) → W (toℕ j) (toℕ i) }) , (λ j → b (toℕ j))
  where open Affine A

-- Parameter values that agree with a network's.
DenseMatch : ∀ {m n} → Affine m n → ⟦ Dense m n s ⟧ₒ → Set ℓ
DenseMatch {m} {n} A θ =
  (∀ (i : Fin m) (j : Fin n) → proj₁ θ (i , j) ≈ Affine.W A (toℕ j) (toℕ i)) ∧
  (∀ (j : Fin n) → proj₂ θ j ≈ Affine.b A (toℕ j))

-- Row z of a batch has the values of a point.
rowᵖ : ∀ {Z m} → P Z → ⟦ Tsr (Z ⊗ ι m) s ⟧ₒ → Point → Set _
rowᵖ {m = m} z X y = ∀ (i : Fin m) → X (z , i) ≈ y (toℕ i)

------------------------------------------------------------------------
-- Any family of dense layers with the entry law

module Rows (Z : Prod)
  (D : ∀ {Γ : Cx} {m n} → Tm Γ (Tsr (Z ⊗ ι m) s) → Tm Γ (Dense m n s) → Tm Γ (Tsr (Z ⊗ ι n) s))
  (I : ∀ m n → Rnd.Key FR.⇒ Dense m n s)
  (entry : ∀ {Γ : Cx} {m n} (x : Tm Γ (Tsr (Z ⊗ ι m) s)) (p : Tm Γ (Dense m n s))
             (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) z k →
           ⟦ compile (D x p) ⟧ ρ (z , k)
             ≈ (∑ᶠ m (λ j → ⟦ compile x ⟧ ρ (z , j) * proj₁ (⟦ compile p ⟧ ρ) (j , k))
                + proj₂ (⟦ compile p ⟧ ρ) k)) where

  dense-link : ∀ {Γ : Cx} {m n} (A : Affine m n) (x : Tm Γ (Tsr (Z ⊗ ι m) s))
               (p : Tm Γ (Dense m n s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) z (y : Point) →
               rowᵖ z (⟦ compile x ⟧ ρ) y → DenseMatch A (⟦ compile p ⟧ ρ) →
               rowᵖ z (⟦ compile (D x p) ⟧ ρ) (aff A y)
  dense-link {m = m} A x p ρ z y hx (hW , hb) j =
    trans (entry x p ρ z j)
      (+-cong (trans (∑ᶠ-cong m (λ i → trans (*-cong (hx i) (hW i j)) (*-comm (y (toℕ i)) _)))
                     (∑-Σ m (λ i → Affine.W A (toℕ j) i * y i)))
              (hb j))

  denseL : ∀ m n → Layer (Tsr (Z ⊗ ι m) s) (Tsr (Z ⊗ ι n) s)
  denseL m n = record { Par = Dense m n s ; fwd = D ; init = I m n }

  module Act (f : Body₁ s) (σ : Carrier → Carrier)
             (sem : ∀ {v x} → v ≈ x → Ar.⟦ body₁ f ⟧ (v , lift _) ≈ σ x) where

    stack : ∀ m {D} → Vec ℕ D → ∀ n → Layer (Tsr (Z ⊗ ι m) s) (Tsr (Z ⊗ ι n) s)
    stack = stackOf f denseL

    ParD : ∀ {m D n} → Deep m D n → Set _
    ParD {m} {n = n} N = ⟦ Par (stack m (widths N) n) ⟧ₒ

    paramsᵈ : ∀ {m D n} (N : Deep m D n) → ParD N
    paramsᵈ (out A)   = denseParams A
    paramsᵈ (hid A N) = denseParams A , paramsᵈ N

    Match : ∀ {m D n} (N : Deep m D n) → ParD N → Set ℓ
    Match (out A)   θ = DenseMatch A θ
    Match (hid A N) θ = DenseMatch A (proj₁ θ) ∧ Match N (proj₂ θ)

    Match-refl : ∀ {m D n} (N : Deep m D n) → Match N (paramsᵈ N)
    Match-refl (out A)   = (λ _ _ → refl) , (λ _ → refl)
    Match-refl (hid A N) = ((λ _ _ → refl) , (λ _ → refl)) , Match-refl N

    -- actᵗ reads its input through the identity index map, which is the
    -- identity on positions, though not by computation for a shape Z
    -- that is not closed.
    act-at : ∀ {Γ : Cx} {m} (u : Tm Γ (Tsr (Z ⊗ ι m) s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) q →
             ⟦ compile (actᵗ f u) ⟧ ρ q ≈ Ar.⟦ body₁ f ⟧ (⟦ compile u ⟧ ρ q , lift _)
    act-at {m = m} u ρ q =
      reflexive (≡.cong (λ r → Ar.⟦ body₁ f ⟧ (⟦ compile u ⟧ ρ r , lift _))
                        (≡.trans (⟦⟧-fromⁱ (idⁱ (Z ⊗ ι m)) q) (⟦⟧-id (Z ⊗ ι m) q)))

    fwd-link : ∀ {m D n} (N : Deep m D n) {Γ : Cx} (x : Tm Γ (Tsr (Z ⊗ ι m) s))
               (p : Tm Γ (Par (stack m (widths N) n))) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) z (y : Point) →
               rowᵖ z (⟦ compile x ⟧ ρ) y → Match N (⟦ compile p ⟧ ρ) →
               rowᵖ z (⟦ compile (fwd (stack m (widths N) n) x p) ⟧ ρ) (⟦ N ⟧ᵈ⟨ σ ⟩ y)
    fwd-link (out A)   x p ρ z y hx hp = dense-link A x p ρ z y hx hp
    fwd-link (hid A N) x p ρ z y hx (hA , hN) =
      fwd-link N (actᵗ f (D x (fst p))) (snd p) ρ z (λ i → σ (aff A y i))
        (λ i → trans (act-at (D x (fst p)) ρ (z , i)) (sem (dense-link A x (fst p) ρ z y hx hA i)))
        hN
