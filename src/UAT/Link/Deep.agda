{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The link to the compiler for deep networks (UAT.md, phase 3): every
-- deep ReLU network (UAT.Net.Deep) is a stack of NN.Layer dense layers
-- with ReLU between them, batch 1, in the reference semantics of any
-- lawful model.
--
--   stackᴸ m ws n    dense m w₁ ⊳ relu ▹ dense w₁ w₂ ⊳ relu ▹ … ▹ dense wD n
--                    for the hidden widths ws = w₁ … wD
--   widths, paramsᵈ  a Deep network's hidden widths and its parameters
--                    (as in UAT.Link.MLP: W (i , j) = Wⱼᵢ, bias j = bⱼ)
--   fwd-link         by induction on the network, for a forward pass in
--                    any context whose input and parameters have the
--                    right values (Match); one layer is dense-link
--   deep-link        ⟦ model (stackᴸ …) ⟧ (fromPoint m p , paramsᵈ N) (0 , j)
--                      ≈ ⟦ N ⟧ᵈ p j
--   deep-universal   universality transfers from Deep to the stacks
--   relu-uat-deep    the box theorem (UAT.ReLU.Box) for NN.Layer stacks
--   relu-uat-deep-log  the same with ⌈log₂ (d + 1)⌉ + 1 hidden layers
--                    with d + 1 hidden layers
--
-- Same model requirements as UAT.Link.MLP (LawfulDeriv, LawfulTies).
--
-- These are the case σ = relu of UAT.Link.ActDeep (phase 7, step 10),
-- which has the proofs; here the general ones are used at the program's
-- relu (UAT.Link.MLP.reluB, relu-sem), and ⟦ N ⟧ᵈ⟨ relu ⟩ is turned into
-- ⟦ N ⟧ᵈ by UAT.Act.Base.⟦⟧ᵈ⟨relu⟩.  stackᴸ is stackᴬ reluB, the same
-- term, so the emitted programs are unchanged.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies; ⊔≈∨)

module UAT.Link.Deep
  {k ℓ ℓ₂} (Rs : Scalar → Semiring k ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (law : LawfulReal Rs ops s ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law) where

open import Data.Fin.Base using (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import Signature.Linalg using (module Reference)
open import NN.Layer using (Layer; Par; fwd; _▹_; _⊳_; model)
open import NN.MLP using (Batch; dense) renaming (relu to reluᵗ)
open import Surface.Linalg using (Tm; Cx; ⟪_⟫; compile)

open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ)
open LawfulReal law using (isFloatˢ; isOrderedHeytingField)
open LawfulDeriv dlaw using (isLattice; isArchimedean)
open Semiring (Rs s) using (Carrier; _≈_)

F = isOrderedHeytingField
L = isLattice

open import UAT.Base F L using (Point; Universal; IsUniformlyContinuousᴮ)
open import UAT.Net.Shallow F L using (relu)
open import UAT.Net.Deep F L using (Deep; ⟦_⟧ᵈ; DeepReLU-UAT)
open import UAT.Act.Base F L using (⟦⟧ᵈ⟨relu⟩; DeepReLU⇒DeepUAT)
open import UAT.ReLU.Box F L using (relu-uat-box; relu-uat-box-log)
open import Data.Nat.Logarithm using (⌈log₂_⌉)
open import UAT.Link.ActMLP Rs ops s law dlaw using (fromPoint)
open import UAT.Link.MLP Rs ops s law dlaw ties using (reluB; relu-sem)
open import UAT.Link.ActDeep Rs ops s law dlaw
  using (widths; denseParams; DenseMatch; _≗ᵖ_; dense-link)
  public
import UAT.Link.ActDeep Rs ops s law dlaw as A
private module G = A.Act reluB relu relu-sem

------------------------------------------------------------------------
-- Stacks of dense layers, and the parameters of a Deep network

-- dense m w₁ ⊳ relu ▹ dense w₁ w₂ ⊳ relu ▹ … ▹ dense wD n, for the
-- hidden widths ws = w₁ … wD: stackᴬ reluB, whose recursion is
--   stackᴸ m (w ∷ ws) n = dense m w ⊳ relu ▹ stackᴸ w ws n
-- (NN.MLP.relu is actᵗ reluB; checked for a concrete stack in
-- stackᴸ-unfold).
stackᴸ : ∀ m {D} → Vec ℕ D → ∀ n → Layer (Batch 1 m s) (Batch 1 n s)
stackᴸ = G.stackᴬ

stackᴸ-unfold : ∀ m w {D} (ws : Vec ℕ D) n →
  stackᴸ m (w ∷ ws) n ≡ dense s isFloatˢ 1 m w ⊳ reluᵗ {fl = isFloatˢ} ▹ stackᴸ w ws n
stackᴸ-unfold m w ws n = ≡.refl

ParD : ∀ {m D n} → Deep m D n → Set _
ParD {m} {n = n} N = ⟦ Par (stackᴸ m (widths N) n) ⟧ₒ

paramsᵈ : ∀ {m D n} (N : Deep m D n) → ParD N
paramsᵈ = G.paramsᵈ

Match : ∀ {m D n} (N : Deep m D n) → ParD N → Set ℓ
Match = G.Match

Match-refl : ∀ {m D n} (N : Deep m D n) → Match N (paramsᵈ N)
Match-refl = G.Match-refl

------------------------------------------------------------------------
-- The link, by induction (the general one, at relu)

private
  ≗ᵖ-resp : ∀ {m} (X : ⟦ Batch 1 m s ⟧ₒ) {g g′ : Point} → g ≡ g′ → X ≗ᵖ g → X ≗ᵖ g′
  ≗ᵖ-resp _ ≡.refl h = h

fwd-link : ∀ {m D n} (N : Deep m D n) {Γ : Cx} (x : Tm Γ (Batch 1 m s))
           (p : Tm Γ (Par (stackᴸ m (widths N) n))) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) (y : Point) →
           ⟦ compile x ⟧ ρ ≗ᵖ y → Match N (⟦ compile p ⟧ ρ) →
           ⟦ compile (fwd (stackᴸ m (widths N) n) x p) ⟧ ρ ≗ᵖ ⟦ N ⟧ᵈ y
fwd-link N x p ρ y hx hp =
  ≗ᵖ-resp (⟦ compile (fwd (stackᴸ _ (widths N) _) x p) ⟧ ρ) (⟦⟧ᵈ⟨relu⟩ N y) (G.fwd-link N x p ρ y hx hp)

deep-link : ∀ {m D n} (N : Deep m D n) (y : Point) →
            ⟦ model (stackᴸ m (widths N) n) ⟧ (fromPoint m y , paramsᵈ N) ≗ᵖ ⟦ N ⟧ᵈ y
deep-link N y = ≗ᵖ-resp (⟦ model (stackᴸ _ (widths N) _) ⟧ (fromPoint _ y , paramsᵈ N)) (⟦⟧ᵈ⟨relu⟩ N y) (G.deep-link N y)

------------------------------------------------------------------------
-- Universality

-- Stacks with D hidden layers on d inputs and one output, any widths.
DeepMLP : ℕ → ℕ → Set _
DeepMLP d D = Σ[ ws ∈ Vec ℕ D ] ⟦ Par (stackᴸ d ws 1) ⟧ₒ

⟦_⟧ᴰ : ∀ {d D} → DeepMLP d D → Point → Carrier
⟦_⟧ᴰ {d} (ws , θ) p = ⟦ model (stackᴸ d ws 1) ⟧ (fromPoint d p , θ) (zero , zero)

deep-universal : ∀ d D l u → DeepReLU-UAT d D l u →
  Universal d (DeepMLP d D) ⟦_⟧ᴰ l u (IsUniformlyContinuousᴮ d l u)
deep-universal d D l u uat = G.deep-universal d D l u (DeepReLU⇒DeepUAT uat)

-- The box theorem of phase 3, for NN.Layer stacks with d + 1 hidden layers.
relu-uat-deep : ∀ d l u → Universal d (DeepMLP d (ℕ.suc d)) ⟦_⟧ᴰ l u (IsUniformlyContinuousᴮ d l u)
relu-uat-deep d l u = deep-universal d (ℕ.suc d) l u (relu-uat-box isArchimedean d l u)

-- With balanced trees: ⌈log₂ (d + 1)⌉ + 1 hidden layers.
relu-uat-deep-log : ∀ d l u →
  Universal d (DeepMLP d (ℕ.suc ⌈log₂ ℕ.suc d ⌉)) ⟦_⟧ᴰ l u (IsUniformlyContinuousᴮ d l u)
relu-uat-deep-log d l u =
  deep-universal d (ℕ.suc ⌈log₂ ℕ.suc d ⌉) l u (relu-uat-box-log isArchimedean d l u)
