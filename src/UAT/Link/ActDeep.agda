{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The link to the compiler for deep networks with any activation
-- (UAT.md, phase 7, step 10): every deep network (UAT.Net.Deep) with
-- the activation σ is a stack of NN.Layer dense layers with the program
-- activation f between them, batch 1, in the reference semantics of any
-- lawful model.  UAT.Link.Deep is the case of ReLU (phase 3).
--
--   widths, paramsᵈ, Match   a Deep network's hidden widths, its
--                    parameters (as in UAT.Link.ActMLP: W (i , j) = Wⱼᵢ,
--                    bias j = bⱼ), and parameter values that agree
--   dense-link       one dense layer
--   module Act f σ sem   (sem: v ≈ x → ⟦ f ⟧ (v , tt) ≈ σ x, as in
--                    UAT.Link.ActMLP):
--     stackᴬ m ws n  dense m w₁ ⊳ actᵗ f ▹ dense w₁ w₂ ⊳ actᵗ f ▹ … ▹ dense wD n
--     fwd-link       by induction on the network, for a forward pass in
--                    any context whose input and parameters have the
--                    right values (Match); one layer is dense-link
--     deep-link      ⟦ model (stackᴬ …) ⟧ (fromPoint m p , paramsᵈ N) (0 , j)
--                      ≈ ⟦ N ⟧ᵈ⟨ σ ⟩ p j
--     deep-universal DeepUAT σ d D l u → universality for the stacks
--
-- Model requirements: LawfulReal and LawfulDeriv only.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv)

module UAT.Link.ActDeep
  {k ℓ ℓ₂} (Rs : Scalar → Semiring k ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (law : LawfulReal Rs ops s ℓ₂) (dlaw : LawfulDeriv law) where

open import Data.Fin.Base using (Fin; zero; toℕ)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Level using (lift)

open import Signature.Linalg using (module Reference)
import Signature.Linalg.Named as N
open import NN.Layer using (Layer; Par; fwd; _▹_; _⊳_; model)
open import NN.MLP using (Batch; Dense; dense; denseᵗ)
open import NN.Activation using (actᵗ)
open import Surface.Linalg using (Tm; Cx; ⟪_⟫; compile; var; here; there; fst; snd; Body₁; body₁)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ; module Ar)
open N.Laws Rs ops using (matmul-entry)
open LawfulReal law using (isFloatˢ; isOrderedHeytingField)
open LawfulDeriv dlaw using (isLattice)
open Semiring (Rs s) using (Carrier; _≈_; _+_; _*_)

F = isOrderedHeytingField
L = isLattice

open IsOrderedHeytingField F
  using (refl; sym; trans; +-cong; +-congˡ; *-cong; *-comm; -‿cong; ≤-respˡ-≈)
open import Data.Real.Abstract.Field.Abs F L using (∣∣-cong)
open import Linear.Sum (Rs s) using (∑ᶠ-cong)

open import UAT.Base F L using (Point; Universal; IsUniformlyContinuousᴮ)
open import UAT.Net.Deep F L using (Affine; aff; Deep; out; hid)
open import UAT.Act.Base F L using (⟦_⟧ᵈ⟨_⟩; DeepUAT)
open import UAT.Link.ActMLP Rs ops s law dlaw using (fromPoint; ∑-Σ)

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

-- The values of a batch-1 input term, as a point.
_≗ᵖ_ : ∀ {m} → ⟦ Batch 1 m s ⟧ₒ → Point → Set _
_≗ᵖ_ {m} X y = ∀ (i : Fin m) → X (zero , i) ≈ y (toℕ i)

dense-link : ∀ {Γ : Cx} {m n} (A : Affine m n) (x : Tm Γ (Batch 1 m s)) (p : Tm Γ (Dense m n s))
             (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) (y : Point) →
             ⟦ compile x ⟧ ρ ≗ᵖ y → DenseMatch A (⟦ compile p ⟧ ρ) →
             ⟦ compile (denseᵗ x p) ⟧ ρ ≗ᵖ aff A y
dense-link {m = m} {n} A x p ρ y hx (hW , hb) j =
  +-cong (trans (matmul-entry s 1 m n (⟦ compile x ⟧ ρ) (proj₁ (⟦ compile p ⟧ ρ)) zero j)
         (trans (∑ᶠ-cong m (λ i → trans (*-cong (hx i) (hW i j)) (*-comm (y (toℕ i)) _)))
                (∑-Σ m (λ i → Affine.W A (toℕ j) i * y i))))
         (hb j)

------------------------------------------------------------------------
-- The link, for a program activation f and an abstract σ

module Act (f : Body₁ s) (σ : Carrier → Carrier)
           (sem : ∀ {v x} → v ≈ x → Ar.⟦ body₁ f ⟧ (v , lift _) ≈ σ x) where

  stackᴬ : ∀ m {D} → Vec ℕ D → ∀ n → Layer (Batch 1 m s) (Batch 1 n s)
  stackᴬ m []       n = dense s isFloatˢ 1 m n
  stackᴬ m (w ∷ ws) n = dense s isFloatˢ 1 m w ⊳ actᵗ f ▹ stackᴬ w ws n

  ParD : ∀ {m D n} → Deep m D n → Set _
  ParD {m} {n = n} N = ⟦ Par (stackᴬ m (widths N) n) ⟧ₒ

  paramsᵈ : ∀ {m D n} (N : Deep m D n) → ParD N
  paramsᵈ (out A)   = denseParams A
  paramsᵈ (hid A N) = denseParams A , paramsᵈ N

  Match : ∀ {m D n} (N : Deep m D n) → ParD N → Set ℓ
  Match (out A)   θ = DenseMatch A θ
  Match (hid A N) θ = DenseMatch A (proj₁ θ) ∧ Match N (proj₂ θ)

  Match-refl : ∀ {m D n} (N : Deep m D n) → Match N (paramsᵈ N)
  Match-refl (out A)   = (λ _ _ → refl) , (λ _ → refl)
  Match-refl (hid A N) = ((λ _ _ → refl) , (λ _ → refl)) , Match-refl N

  fwd-link : ∀ {m D n} (N : Deep m D n) {Γ : Cx} (x : Tm Γ (Batch 1 m s))
             (p : Tm Γ (Par (stackᴬ m (widths N) n))) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) (y : Point) →
             ⟦ compile x ⟧ ρ ≗ᵖ y → Match N (⟦ compile p ⟧ ρ) →
             ⟦ compile (fwd (stackᴬ m (widths N) n) x p) ⟧ ρ ≗ᵖ ⟦ N ⟧ᵈ⟨ σ ⟩ y
  fwd-link (out A)   x p ρ y hx hp = dense-link A x p ρ y hx hp
  fwd-link (hid A N) x p ρ y hx (hA , hN) =
    fwd-link N (actᵗ f (denseᵗ x (fst p))) (snd p) ρ (λ i → σ (aff A y i))
      (λ i → sem (dense-link A x (fst p) ρ y hx hA i))
      hN

  deep-link : ∀ {m D n} (N : Deep m D n) (y : Point) →
              ⟦ model (stackᴬ m (widths N) n) ⟧ (fromPoint m y , paramsᵈ N) ≗ᵖ ⟦ N ⟧ᵈ⟨ σ ⟩ y
  deep-link {m} N y = fwd-link N (var (there here)) (var here) _ y (λ i → refl) (Match-refl N)

  --------------------------------------------------------------------
  -- Universality

  -- Stacks with D hidden layers on d inputs and one output, any widths.
  DeepMLP : ℕ → ℕ → Set _
  DeepMLP d D = Σ[ ws ∈ Vec ℕ D ] ⟦ Par (stackᴬ d ws 1) ⟧ₒ

  ⟦_⟧ᴰ : ∀ {d D} → DeepMLP d D → Point → Carrier
  ⟦_⟧ᴰ {d} (ws , θ) p = ⟦ model (stackᴬ d ws 1) ⟧ (fromPoint d p , θ) (zero , zero)

  deep-universal : ∀ d D l u → DeepUAT σ d D l u →
    Universal d (DeepMLP d D) ⟦_⟧ᴰ l u (IsUniformlyContinuousᴮ d l u)
  deep-universal d D l u uat f uc n = (widths N , paramsᵈ N) , within
    where
    N = proj₁ (uat f uc n)
    within : ∀ q q∈ → _
    within q q∈ = ≤-respˡ-≈ (∣∣-cong (+-congˡ (-‿cong (sym (deep-link N q zero)))))
                            (proj₂ (uat f uc n) q q∈)
