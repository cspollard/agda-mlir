{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The link to the compiler for deep sets (UAT.md, phase 4, step 6;
-- PLAN.md §4, "Set, graph and attention models", step 3): every deep-sets
-- network of UAT.Net.Set (ReLU features and readout) is an NN.Set model,
-- with the same reference semantics, and the theorems of UAT.Set and
-- UAT.SetD hold for the compiled models.
--
--   netˡ N net       NN.Set.setNet with ReLU: φ and ρ stacks of dense
--                    layers (NN.Stack) on batches ι N and ι 1
--   paramsˢ net      the parameters of the network
--   fromTuple N d x  the batch of N rows (x 0, …, x (N − 1))
--   setnet-link      ⟦ model (netˡ N net) ⟧ (fromTuple N d x , paramsˢ net)
--                      (0 , 0) ≈ ⟦ net ⟧ˢᵉᵗᵈ N x
--   relu-deep-setsᵈ-nn  UAT.SetD's theorem for the models: every target
--                    that is uniformly continuous and symmetric is
--                    approximated by compiled models of fixed φ depth
--   relu-deep-sets-nn   the same for elements in A (UAT.Set), d = 1
--
-- Model requirements as UAT.Link.Deep: LawfulReal, LawfulDeriv, LawfulTies.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)

module UAT.Link.Set
  {k ℓ ℓ₂} (Rs : Scalar → Semiring k ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (law : LawfulReal Rs ops s ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law) where

open import Data.Fin.Base using (Fin; zero; toℕ)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Nat.Logarithm using (⌈log₂_⌉)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import Syntax.Ty using (Obj)
open import Linear.Index using (Prod; ι; _⊗_)
open import Signature.Arith using (isFloat)
open import Signature.Linalg using (Tsr; module Reference)
open import NN.Layer using (Layer; Par; fwd; _▹_; _⊳_; model; zerosᴿ)
open import NN.MLP using (Batch; Dense)
import NN.Random as Rnd
import Syntax.Free Rnd.LI as FR
open import NN.Stack using (denseᶻ; stackᶻ)
import NN.Stack as St
import NN.Aggregate as Agg
import NN.Set as NS
open import Surface.Linalg using (Tm; Cx; ⟪_⟫; compile; var; here; there; fst; snd)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ)
open LawfulReal law using (isFloatˢ; isOrderedHeytingField)
open LawfulDeriv dlaw using (isLattice; isArchimedean)
open Semiring (Rs s) using (Carrier; _≈_)

F = isOrderedHeytingField
L = isLattice

open IsOrderedHeytingField F
  using (refl; sym; trans; +-congˡ; -‿cong; ≤-respˡ-≈; _-_; _≤_)
open import Data.Real.Abstract.Field.Abs F L using (∣∣-cong; ∣_∣)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Linear.Sum (Rs s) using (∑ᶠ-cong)

open import UAT.Base F L
  using (Point; Tuple; Universal; IsUniformlyContinuousᴮ; IsUniformlyContinuousᵀ; Symmetric;
         Symmetricᵀ; _∈ᵀ[_,_])
open import UAT.Net.Shallow F L using (relu)
open import UAT.Net.Deep F L using (Deep)
open import UAT.Net.Set F L using (SetNet; SetNetᵈ; ⟦_⟧ˢᵉᵗ; ⟦_⟧ˢᵉᵗᵈ; DeepSets-UAT; DeepSetsᵈ-UAT)
open import UAT.Act.Base F L using (⟦⟧ᵈ⟨relu⟩)
open import UAT.Set F L using (relu-deep-sets)
open import UAT.SetD F L using (relu-deep-setsᵈ)
open import UAT.Link.ActMLP Rs ops s law dlaw using (∑-Σ)
open import UAT.Link.MLP Rs ops s law dlaw ties using (reluB; relu-sem)
open import UAT.Link.ActRows Rs ops s law dlaw using (widths; rowᵖ; module Rows)

------------------------------------------------------------------------
-- Dense layers over the batch shape ι N: the Rows link

module RW (Z : Prod) (v : St.Valid Z) =
  Rows Z (λ x p → denseᶻ v x p)
       (λ m n → FR.⟨ Rnd.he (ι m ⊗ ι n) s {isFloatˢ} m , zerosᴿ s (ι n) ⟩)
       (λ x p ρ z j → St.Laws.denseᶻ-entry Rs ops s v x p ρ z j)

module RA (Z : Prod) (v : St.Valid Z) = RW.Act Z v reluB relu relu-sem

-- The batch shapes in use have closed validity evidence.
vN : ∀ N → St.Valid (ι N)
vN N _ _ = _

v1 : St.Valid (ι 1)
v1 = vN 1

vP : ∀ N K → Agg.Valid N (ι K)
vP N K = _

-- The stack at relu, as NN.Stack.stackᶻ.
stackᴿ : ∀ N m {D} → Vec ℕ D → ∀ n → Layer (Tsr (ι N ⊗ ι m) s) (Tsr (ι N ⊗ ι n) s)
stackᴿ N = stackᶻ s isFloatˢ reluB (ι N) (vN N)

------------------------------------------------------------------------
-- The model of a network

fromTuple : ∀ N d → Tuple → ⟦ Batch N d s ⟧ₒ
fromTuple N d x (i , j) = x (toℕ i) (toℕ j)

netˡ : ∀ N {d Dφ} (net : SetNetᵈ d Dφ) → Layer (Batch N d s) (Batch 1 1 s)
netˡ N {d} net =
  NS.setNet s isFloatˢ reluB N d (widths φ) K (widths ρ) 1 (vP N K) (vN N) v1
  where open SetNetᵈ net

paramsˢ : ∀ N {d Dφ} (net : SetNetᵈ d Dφ) → ⟦ Par (netˡ N net) ⟧ₒ
paramsˢ N net = RA.paramsᵈ (ι N) (vN N) φ , RA.paramsᵈ (ι 1) v1 ρ
  where open SetNetᵈ net

private
  ≡-at : ∀ {X : Carrier} {g g′ : Point} (j : ℕ) → g ≡ g′ → X ≈ g j → X ≈ g′ j
  ≡-at j ≡.refl h = h

-- The network at the compiled model's values: the φ stack row by row
-- (Rows link), summed over the rows by poolˢ-entry, then the ρ stack.
fwd-linkˢ : ∀ N {d Dφ} (net : SetNetᵈ d Dφ) {Γ : Cx} (x : Tm Γ (Batch N d s))
            (p : Tm Γ (Par (netˡ N net))) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) (X : Tuple) →
            (∀ i j → ⟦ compile x ⟧ ρ (i , j) ≈ X (toℕ i) (toℕ j)) →
            RA.Match (ι N) (vN N) (SetNetᵈ.φ net) (proj₁ (⟦ compile p ⟧ ρ)) →
            RA.Match (ι 1) v1 (SetNetᵈ.ρ net) (proj₂ (⟦ compile p ⟧ ρ)) →
            ⟦ compile (fwd (netˡ N net) x p) ⟧ ρ (zero , zero) ≈ ⟦ net ⟧ˢᵉᵗᵈ N X
fwd-linkˢ N {d} net x p ρ X hx hφ hρ =
  ≡-at 0 (⟦⟧ᵈ⟨relu⟩ ρN Zpt)
    (RA.fwd-link (ι 1) v1 ρN (NS.poolˢ (vP N K) (fwd (stackᴿ N d (widths φN) K) x (fst p)))
                 (snd p) ρ zero Zpt pooled hρ zero)
  where
  open SetNetᵈ net renaming (φ to φN; ρ to ρN)
  open import UAT.Net.Deep F L using (⟦_⟧ᵈ)

  Zpt : Point
  Zpt k = Σ[< N ] (λ i → ⟦ φN ⟧ᵈ (X i) k)

  U : Tm _ (Batch N K s)
  U = fwd (stackᴿ N d (widths φN) K) x (fst p)

  rows : ∀ i (j : Fin K) → ⟦ compile U ⟧ ρ (i , j) ≈ ⟦ φN ⟧ᵈ (X (toℕ i)) (toℕ j)
  rows i j = ≡-at (toℕ j) (⟦⟧ᵈ⟨relu⟩ φN (X (toℕ i)))
               (RA.fwd-link (ι N) (vN N) φN x (fst p) ρ i (X (toℕ i)) (λ j′ → hx i j′) hφ j)

  pooled : rowᵖ zero (⟦ compile (NS.poolˢ (vP N K) U) ⟧ ρ) Zpt
  pooled j =
    trans (NS.Laws.poolˢ-entry Rs ops s (vP N K) U ρ zero j)
    (trans (∑ᶠ-cong N (λ i → rows i j))
           (∑-Σ N (λ i → ⟦ φN ⟧ᵈ (X i) (toℕ j))))

-- The closed program, at the parameters of the network.
setnet-link : ∀ N {d Dφ} (net : SetNetᵈ d Dφ) (X : Tuple) →
              ⟦ model (netˡ N net) ⟧ (fromTuple N d X , paramsˢ N net) (zero , zero)
              ≈ ⟦ net ⟧ˢᵉᵗᵈ N X
setnet-link N net X =
  fwd-linkˢ N net (var (there here)) (var here) _ X (λ i j → refl)
            (RA.Match-refl (ι N) (vN N) (SetNetᵈ.φ net)) (RA.Match-refl (ι 1) v1 (SetNetᵈ.ρ net))

------------------------------------------------------------------------
-- Universality

-- Deep-sets models on N elements of dimension d, with φ of Dφ hidden
-- layers: latent width, ρ's hidden widths, all parameters.
SetModel : ℕ → ℕ → ℕ → Set _
SetModel N d Dφ =
  Σ[ K ∈ ℕ ] Σ[ Dρ ∈ ℕ ] Σ[ ws ∈ Vec ℕ Dφ ] Σ[ us ∈ Vec ℕ Dρ ]
    ⟦ Par (NS.setNet s isFloatˢ reluB N d ws K us 1 (vP N K) (vN N) v1) ⟧ₒ

⟦_⟧ᴹ : ∀ {N d Dφ} → SetModel N d Dφ → Tuple → Carrier
⟦_⟧ᴹ {N} {d} (K , Dρ , ws , us , θ) X =
  ⟦ model (NS.setNet s isFloatˢ reluB N d ws K us 1 (vP N K) (vN N) v1) ⟧
    (fromTuple N d X , θ) (zero , zero)

toModel : ∀ N {d Dφ} → SetNetᵈ d Dφ → SetModel N d Dφ
toModel N net = K , Dρ , widths φ , widths ρ , paramsˢ N net
  where open SetNetᵈ net

⟦toModel⟧ : ∀ N {d Dφ} (net : SetNetᵈ d Dφ) X → ⟦ toModel N net ⟧ᴹ X ≈ ⟦ net ⟧ˢᵉᵗᵈ N X
⟦toModel⟧ N net X = setnet-link N net X

-- UAT.SetD's statement, for the compiled models.
DeepSetsᵈ-NN : (d Dφ N : ℕ) (l u : Point) → Set _
DeepSetsᵈ-NN d Dφ N l u =
  ∀ f → IsUniformlyContinuousᵀ N d l u f ∧ Symmetricᵀ N f →
  ∀ n → Σ[ m ∈ SetModel N d Dφ ] (∀ x → _∈ᵀ[_,_] {N} {d} x l u → ∣ f x - ⟦ m ⟧ᴹ x ∣ ≤ 1/[1+ n ])

setmodel-universalᵈ : ∀ d Dφ N l u → DeepSetsᵈ-UAT d Dφ N l u → DeepSetsᵈ-NN d Dφ N l u
setmodel-universalᵈ d Dφ N l u uat f hf n = toModel N net , within
  where
  net = proj₁ (uat f hf n)
  within : ∀ x x∈ → _
  within x x∈ = ≤-respˡ-≈ (∣∣-cong (+-congˡ (-‿cong (sym (⟦toModel⟧ N net x)))))
                          (proj₂ (uat f hf n) x x∈)

relu-deep-setsᵈ-nn : ∀ d N l u → DeepSetsᵈ-NN d (ℕ.suc ⌈log₂ (ℕ.suc d) ⌉ ℕ.+ 1) N l u
relu-deep-setsᵈ-nn d N l u = setmodel-universalᵈ d _ N l u (relu-deep-setsᵈ isArchimedean d N l u)

-- Elements in A: d = 1, the point (x 0, …, x (N − 1)) as the tuple (x i, 0, …).
SetNet→ᵈ : ∀ {Dφ} → SetNet Dφ → SetNetᵈ 1 Dφ
SetNet→ᵈ net = record { K = K ; Dρ = Dρ ; φ = φ ; ρ = ρ } where open SetNet net

DeepSets-NN : (Dφ N : ℕ) (l u : Carrier) → Set _
DeepSets-NN Dφ N l u =
  Universal N (SetModel N 1 Dφ) (λ m x → ⟦ m ⟧ᴹ (λ i _ → x i)) (λ _ → l) (λ _ → u)
            (λ f → IsUniformlyContinuousᴮ N (λ _ → l) (λ _ → u) f ∧ Symmetric N f)

relu-deep-sets-nn : ∀ N l u → l ≤ u → DeepSets-NN 1 N l u
relu-deep-sets-nn N l u l≤u f hf n =
  toModel N (SetNet→ᵈ net) , λ x x∈ →
    ≤-respˡ-≈ (∣∣-cong (+-congˡ (-‿cong (sym (⟦toModel⟧ N (SetNet→ᵈ net) (λ i _ → x i))))))
              (proj₂ (relu-deep-sets isArchimedean N l u l≤u f hf n) x x∈)
  where net = proj₁ (relu-deep-sets isArchimedean N l u l≤u f hf n)
