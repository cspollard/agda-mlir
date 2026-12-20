{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The link to the compiler for message-passing networks (UAT.md, phase 5,
-- step 5; PLAN.md §4, "Set, graph and attention models", step 5): every
-- MPNN with wide rounds (UAT.Net.Graph.MPNNʷ) is an NN.Graph model, with
-- the same reference semantics, and the approximation theorem of
-- UAT.Graph.MPNN holds for the compiled models.
--
--   netᴳ n g          the layer of g: NN.Graph.roundˡ for each round,
--                     in sequence (NN.Graph._⋙_), then NN.Set's deepSet
--   paramsᴳ n g       the parameters of g
--   fromEdges n c E   the edge tensor of E
--   graph-link        ⟦ model (netᴳ n g) ⟧ ((fromEdges E , fromTuple h) , paramsᴳ g)
--                       (0 , 0) ≈ ⟦ g ⟧ʷᵍ n E h
--   relu-mpnn-nn      UAT.Graph.MPNN's theorem for the models
--
-- The proof goes round by round: the messages (w, v) of a round are rows
-- of a batch of shape ι n ⊗ ι n, to which UAT.Link.ActRows applies after
-- the split first layer (split-link); the sum over w is NN.Aggregate's;
-- ρ is a stack on the batch of nodes (UAT.Link.ActRows again).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal; LawfulDeriv; LawfulTies)

module UAT.Link.Graph
  {k ℓ ℓ₂} (Rs : Scalar → Semiring k ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) (s : Scalar)
  (law : LawfulReal Rs ops s ℓ₂) (dlaw : LawfulDeriv law) (ties : LawfulTies law) where

open import Data.Fin.Base using (Fin; zero; toℕ)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import Syntax.Ty using (Obj; _×_)
open import Linear.Index using (Prod; ι; _⊗_)
open import Signature.Linalg using (Tsr; module Reference)
open import NN.Layer using (Layer; Par; fwd; model)
open import NN.MLP using (Batch)
import NN.Stack as St
import NN.Graph as NG
open import NN.Graph using (Edge; Msg; Split; vZ; vA; _⋙_; onSnd)
import Surface.Linalg
open import Surface.Linalg using (Tm; Cx; ⟪_⟫; compile; fst; snd)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

open Reference (λ s → Semiring.rawSemiring (Rs s)) ops using (⟦_⟧; ⟦_⟧ₒ)
open LawfulReal law using (isFloatˢ; isOrderedHeytingField)
open LawfulDeriv dlaw using (isLattice; isArchimedean)
open Semiring (Rs s) using (Carrier; _≈_; _+_; _*_; reflexive)

F = isOrderedHeytingField
L = isLattice

open IsOrderedHeytingField F
  using (refl; sym; trans; +-cong; +-congˡ; -‿cong; ≤-respˡ-≈; *-cong; *-comm; _-_; _≤_)
open import Data.Real.Abstract.Field.Abs F L using (∣∣-cong; ∣_∣)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-cong; Σ-split)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Linear.Sum (Rs s) using (∑ᶠ-cong)

open import UAT.Base F L using (Point; Tuple; _∈ᵀ[_,_]; IsPerm)
open import UAT.Graph.Base F L using (Edges; cat; _∈ᴱ[_,_]; relabelᴱ; relabelᵀ)
open import UAT.Net.Deep F L using (Affine; module Affine; aff; Deep; out; hid; ⟦_⟧ᵈ)
open import UAT.Net.Set F L using (SetNetᵈ; ⟦_⟧ˢᵉᵗᵈ)
open import UAT.Net.Graph F L
  using (WideNet; ⟦_⟧ʷ; MPNN; readout; round; MPNNʷ; readoutʷ; roundʷ; msgs; stepʷ; ⟦_⟧ʷᵍ; stepʷ-relabel; ⟦⟧ʷᵍ-relabel;
         ⟦_⟧ᵍ; toWide; ⟦toWide⟧; rounds)
open import UAT.Graph.MPNN F L using (MP; ⟦_⟧ᵐᵖ; roundsᵗ; relu-mpnn)
open import UAT.Act.Base F L using (⟦⟧ᵈ⟨relu⟩)
open import UAT.Link.ActMLP Rs ops s law dlaw using (∑-Σ)
open import UAT.Link.MLP Rs ops s law dlaw ties using (relu-sem; reluB)
open import UAT.Link.ActRows Rs ops s law dlaw using (widths; rowᵖ)
open import UAT.Link.Set Rs ops s law dlaw ties
  using (module RA; vN; netˡ; paramsˢ; fwd-linkˢ; fromTuple)
open import NN.Activation using (actᵗ)

------------------------------------------------------------------------
-- The split first layer

fromEdges : ∀ n c → Edges → ⟦ Edge n c s ⟧ₒ
fromEdges n c E ((v , w) , j) = E (toℕ v) (toℕ w) (toℕ j)

-- Parameters of the split layer: W_E (j , k) = W k j, W_h (j , k) = W k (c + j).
splitP : ∀ c d {a} → Affine (c ℕ.+ d) a → ⟦ Split c d a s ⟧ₒ
splitP c d A =
  ((λ { (j , k) → W (toℕ k) (toℕ j) }) , (λ { (j , k) → W (toℕ k) (c ℕ.+ toℕ j) })) , (λ k → b (toℕ k))
  where open Affine A

SplitMatch : ∀ c d {a} → Affine (c ℕ.+ d) a → ⟦ Split c d a s ⟧ₒ → Set ℓ
SplitMatch c d {a} A θ =
  (∀ (j : Fin c) (k : Fin a) → proj₁ (proj₁ θ) (j , k) ≈ Affine.W A (toℕ k) (toℕ j)) ∧
  (∀ (j : Fin d) (k : Fin a) → proj₂ (proj₁ θ) (j , k) ≈ Affine.W A (toℕ k) (c ℕ.+ toℕ j)) ∧
  (∀ (k : Fin a) → proj₂ θ k ≈ Affine.b A (toℕ k))

cat-< : ∀ c (e h : Point) i → i ℕ.< c → cat c e h i ≡ e i
cat-< ℕ.zero    e h i       ()
cat-< (ℕ.suc c) e h ℕ.zero    _             = ≡.refl
cat-< (ℕ.suc c) e h (ℕ.suc i) (ℕ.s≤s i<c) = cat-< c (λ j → e (ℕ.suc j)) h i i<c

cat-+ : ∀ c (e h : Point) i → cat c e h (c ℕ.+ i) ≡ h i
cat-+ ℕ.zero    e h i = ≡.refl
cat-+ (ℕ.suc c) e h i = cat-+ c (λ j → e (ℕ.suc j)) h i

-- The affine map at a concatenation.
aff-cat : ∀ c d {a} (A : Affine (c ℕ.+ d) a) (e h : Point) k →
          aff A (cat c e h) k
          ≈ (((Σ[< c ] λ i → Affine.W A k i * e i) + (Σ[< d ] λ i → Affine.W A k (c ℕ.+ i) * h i))
             + Affine.b A k)
aff-cat c d A e h k =
  +-cong (trans (Σ-split (λ i → W k i * cat c e h i) c d)
                (+-cong (Σ-cong< c (λ i i<c → *-cong refl (reflexive (cat-< c e h i i<c))))
                        (Σ-cong d (λ i → *-cong refl (reflexive (cat-+ c e h i))))))
         refl
  where open Affine A

-- The split layer computes the affine map at the message of w to v.
split-link : ∀ n c d {a} (A : Affine (c ℕ.+ d) a) {Γ : Cx}
             (xE : Tm Γ (Edge n c s)) (xh : Tm Γ (Batch n d s)) (q : Tm Γ (Split c d a s))
             (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) (E : Edges) (h : Tuple) →
             (∀ v w j → ⟦ compile xE ⟧ ρ ((v , w) , j) ≈ E (toℕ v) (toℕ w) (toℕ j)) →
             (∀ w j → ⟦ compile xh ⟧ ρ (w , j) ≈ h (toℕ w) (toℕ j)) →
             SplitMatch c d A (⟦ compile q ⟧ ρ) → ∀ w v k →
             ⟦ compile (NG.splitᵗ xE xh q) ⟧ ρ ((w , v) , k) ≈ aff A (msgs c E h (toℕ v) (toℕ w)) (toℕ k)
split-link n c d A xE xh q ρ E h hE hh (hWE , hWh , hb) w v k =
  trans (NG.Laws.split-entry Rs ops s xE xh q ρ w v k)
  (trans (+-cong (+-cong (trans (∑ᶠ-cong c (λ j → trans (*-cong (hE v w j) (hWE j k))
                                                         (*-comm (E (toℕ v) (toℕ w) (toℕ j)) _)))
                               (∑-Σ c (λ j → Affine.W A (toℕ k) j * E (toℕ v) (toℕ w) j)))
                         (trans (∑ᶠ-cong d (λ j → trans (*-cong (hh w (j)) (hWh j k))
                                                         (*-comm (h (toℕ w) (toℕ j)) _)))
                               (∑-Σ d (λ j → Affine.W A (toℕ k) (c ℕ.+ j) * h (toℕ w) j))))
                 (hb k))
         (sym (aff-cat c d A (E (toℕ v) (toℕ w)) (h (toℕ w)) (toℕ k))))

------------------------------------------------------------------------
-- φ: the split layer, then a stack on the messages

private
  ≡-row : ∀ {Z} {m} z (X : ⟦ Tsr (Z ⊗ ι m) s ⟧ₒ) {y y′ : Point} →
          y ≡ y′ → rowᵖ z X y → rowᵖ z X y′
  ≡-row z X ≡.refl r = r

-- φ at relu, as a layer, with the parameters of a Deep network.
φP : ∀ n c d {D K} (N : Deep (c ℕ.+ d) D K) →
     ⟦ Par (NG.φˡ s isFloatˢ reluB n c d (widths N) K) ⟧ₒ
φP n c d (out A)   = splitP c d A
φP n c d (hid A N) = splitP c d A , RA.paramsᵈ (ι n ⊗ ι n) (vZ n) N

PMatch : ∀ n c d {D K} (N : Deep (c ℕ.+ d) D K) →
         ⟦ Par (NG.φˡ s isFloatˢ reluB n c d (widths N) K) ⟧ₒ → Set ℓ
PMatch n c d (out A)   θ = SplitMatch c d A θ
PMatch n c d (hid A N) θ = SplitMatch c d A (proj₁ θ) ∧ RA.Match (ι n ⊗ ι n) (vZ n) N (proj₂ θ)

PMatch-refl : ∀ n c d {D K} (N : Deep (c ℕ.+ d) D K) → PMatch n c d N (φP n c d N)
PMatch-refl n c d (out A)   = (λ _ _ → refl) , (λ _ _ → refl) , (λ _ → refl)
PMatch-refl n c d (hid A N) =
  ((λ _ _ → refl) , (λ _ _ → refl) , (λ _ → refl)) , RA.Match-refl (ι n ⊗ ι n) (vZ n) N

-- The messages (w , v) of a graph, row by row.
φ-link : ∀ n c d {D K} (N : Deep (c ℕ.+ d) D K) {Γ : Cx}
         (x : Tm Γ (Edge n c s × Batch n d s))
         (p : Tm Γ (Par (NG.φˡ s isFloatˢ reluB n c d (widths N) K))) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ)
         (E : Edges) (h : Tuple) →
         (∀ v w j → ⟦ compile (fst x) ⟧ ρ ((v , w) , j) ≈ E (toℕ v) (toℕ w) (toℕ j)) →
         (∀ w j → ⟦ compile (snd x) ⟧ ρ (w , j) ≈ h (toℕ w) (toℕ j)) →
         PMatch n c d N (⟦ compile p ⟧ ρ) → ∀ w v →
         rowᵖ (w , v) (⟦ compile (fwd (NG.φˡ s isFloatˢ reluB n c d (widths N) K) x p) ⟧ ρ)
                      (⟦ N ⟧ᵈ (msgs c E h (toℕ v) (toℕ w)))
φ-link n c d (out A) x p ρ E h hE hh hp w v k =
  split-link n c d A (fst x) (snd x) p ρ E h hE hh hp w v k
φ-link n c d {K = K} (hid A N) x p ρ E h hE hh (hA , hN) w v =
  ≡-row (w , v) (⟦ compile (fwd (NG.φˡ s isFloatˢ reluB n c d (widths (hid A N)) K) x p) ⟧ ρ) (⟦⟧ᵈ⟨relu⟩ N _)
    (RA.fwd-link (ι n ⊗ ι n) (vZ n) N (actᵗ reluB (NG.splitᵗ (fst x) (snd x) (fst p))) (snd p) ρ (w , v) _
       (λ i → trans (RA.act-at (ι n ⊗ ι n) (vZ n) (NG.splitᵗ (fst x) (snd x) (fst p)) ρ ((w , v) , i))
                    (relu-sem (split-link n c d A (fst x) (snd x) (fst p) ρ E h hE hh hA w v i)))
       hN)

------------------------------------------------------------------------
-- One round

private
  ≡-at : ∀ {X : Carrier} {g g′ : Point} (j : ℕ) → g ≡ g′ → X ≈ g j → X ≈ g′ j
  ≡-at j ≡.refl h = h

roundP : ∀ n c d {k Dφ} (w : WideNet (c ℕ.+ d) k Dφ) →
         ⟦ Par (NG.roundˡ s isFloatˢ reluB n c d (widths (WideNet.φ w)) (WideNet.K w)
                          (widths (WideNet.ρ w)) k) ⟧ₒ
roundP n c d w = φP n c d (WideNet.φ w) , RA.paramsᵈ (ι n) (vN n) (WideNet.ρ w)

round-link : ∀ n c d {k Dφ} (w : WideNet (c ℕ.+ d) k Dφ) {Γ : Cx}
             (x : Tm Γ (Edge n c s × Batch n d s))
             (p : Tm Γ (Par (NG.roundˡ s isFloatˢ reluB n c d (widths (WideNet.φ w)) (WideNet.K w)
                                      (widths (WideNet.ρ w)) k)))
             (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) (E : Edges) (h : Tuple) →
             (∀ v u j → ⟦ compile (fst x) ⟧ ρ ((v , u) , j) ≈ E (toℕ v) (toℕ u) (toℕ j)) →
             (∀ u j → ⟦ compile (snd x) ⟧ ρ (u , j) ≈ h (toℕ u) (toℕ j)) →
             PMatch n c d (WideNet.φ w) (proj₁ (⟦ compile p ⟧ ρ)) →
             RA.Match (ι n) (vN n) (WideNet.ρ w) (proj₂ (⟦ compile p ⟧ ρ)) → ∀ v j →
             ⟦ compile (fwd (NG.roundˡ s isFloatˢ reluB n c d (widths (WideNet.φ w)) (WideNet.K w)
                                      (widths (WideNet.ρ w)) k) x p) ⟧ ρ (v , j)
             ≈ stepʷ c w n E h (toℕ v) (toℕ j)
round-link n c d {k} w x p ρ E h hE hh hφ hρ v j =
  ≡-at (toℕ j) (⟦⟧ᵈ⟨relu⟩ ρN Zpt)
    (RA.fwd-link (ι n) (vN n) ρN (NG.sumMsg U) (snd p) ρ v Zpt pooled hρ j)
  where
  open WideNet w renaming (φ to φN; ρ to ρN)

  U : Tm _ (NG.Msg n K s)
  U = fwd (NG.φˡ s isFloatˢ reluB n c d (widths φN) K) x (fst p)

  Zpt : Point
  Zpt i = Σ[< n ] (λ u → ⟦ φN ⟧ᵈ (msgs c E h (toℕ v) u) i)

  pooled : rowᵖ v (⟦ compile (NG.sumMsg U) ⟧ ρ) Zpt
  pooled i =
    trans (NG.Laws.sumMsg-entry Rs ops s U ρ v i)
    (trans (∑ᶠ-cong n (λ u → φ-link n c d φN x (fst p) ρ E h hE hh hφ u v i))
           (∑-Σ n (λ u → ⟦ φN ⟧ᵈ (msgs c E h (toℕ v) u) (toℕ i))))

------------------------------------------------------------------------
-- The whole network

netᴳ : ∀ n {c d} → MPNNʷ c d → Layer (Edge n c s × Batch n d s) (Batch 1 1 s)
netᴳ n (readoutʷ net)            = onSnd (netˡ n net)
netᴳ n {c} (roundʷ {d} k w g) =
  NG.roundˡ s isFloatˢ reluB n c d (widths (WideNet.φ w)) (WideNet.K w) (widths (WideNet.ρ w)) k
  ⋙ netᴳ n g

paramsᴳ : ∀ n {c d} (g : MPNNʷ c d) → ⟦ Par (netᴳ n g) ⟧ₒ
paramsᴳ n (readoutʷ net)          = paramsˢ n net
paramsᴳ n {c} (roundʷ {d} k w g)  = roundP n c d w , paramsᴳ n g

private
  matchOf : ∀ Z (v : St.Valid Z) {m D k} (N : Deep m D k) {θ} →
            θ ≡ RA.paramsᵈ Z v N → RA.Match Z v N θ
  matchOf Z v N eq = ≡.subst (RA.Match Z v N) (≡.sym eq) (RA.Match-refl Z v N)

  pmatchOf : ∀ n c d {D K} (N : Deep (c ℕ.+ d) D K) {θ} → θ ≡ φP n c d N → PMatch n c d N θ
  pmatchOf n c d N eq = ≡.subst (PMatch n c d N) (≡.sym eq) (PMatch-refl n c d N)

graph-link : ∀ n {c d} (g : MPNNʷ c d) {Γ : Cx}
             (x : Tm Γ (Edge n c s × Batch n d s)) (p : Tm Γ (Par (netᴳ n g))) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ)
             (E : Edges) (h : Tuple) →
             (∀ v u j → ⟦ compile (fst x) ⟧ ρ ((v , u) , j) ≈ E (toℕ v) (toℕ u) (toℕ j)) →
             (∀ u j → ⟦ compile (snd x) ⟧ ρ (u , j) ≈ h (toℕ u) (toℕ j)) →
             ⟦ compile p ⟧ ρ ≡ paramsᴳ n g →
             ⟦ compile (fwd (netᴳ n g) x p) ⟧ ρ (zero , zero) ≈ ⟦ g ⟧ʷᵍ n E h
graph-link n (readoutʷ net) x p ρ E h hE hh hp =
  fwd-linkˢ n net (snd x) p ρ h hh
    (matchOf (ι n) (vN n) (SetNetᵈ.φ net) (≡.cong proj₁ hp))
    (matchOf (ι 1) (vN 1) (SetNetᵈ.ρ net) (≡.cong proj₂ hp))
graph-link n {c} (roundʷ {d} k w g) x p ρ E h hE hh hp =
  graph-link n g (fst x Surface.Linalg., rd) (snd p) ρ E (stepʷ c w n E h) hE
    (round-link n c d w x (fst p) ρ E h hE hh
       (pmatchOf n c d (WideNet.φ w) (≡.cong (λ q → proj₁ (proj₁ q)) hp))
       (matchOf (ι n) (vN n) (WideNet.ρ w) (≡.cong (λ q → proj₂ (proj₁ q)) hp)))
    (≡.cong proj₂ hp)
  where rd = fwd (NG.roundˡ s isFloatˢ reluB n c d (widths (WideNet.φ w)) (WideNet.K w)
                            (widths (WideNet.ρ w)) k) x (fst p)

-- The closed program, at the parameters of the network.
⟦_⟧ᴳ : ∀ n {c d} → MPNNʷ c d → Edges → Tuple → Carrier
⟦_⟧ᴳ n {c} {d} g E h =
  ⟦ model (netᴳ n g) ⟧ ((fromEdges n c E , fromTuple n d h) , paramsᴳ n g) (zero , zero)

⟦⟧ᴳ-link : ∀ n {c d} (g : MPNNʷ c d) E h → ⟦ n ⟧ᴳ g E h ≈ ⟦ g ⟧ʷᵍ n E h
⟦⟧ᴳ-link n g E h =
  graph-link n g (Surface.Linalg.var (Surface.Linalg.there Surface.Linalg.here))
             (Surface.Linalg.var Surface.Linalg.here) _ E h (λ _ _ _ → refl) (λ _ _ → refl) ≡.refl

------------------------------------------------------------------------
-- Relabelling the nodes

-- One compiled round, at the parameters of w.
⟦_⟧ᴿ : ∀ n c d {k Dφ} → WideNet (c ℕ.+ d) k Dφ → Edges → Tuple → Fin n → Fin k → Carrier
⟦_⟧ᴿ n c d {k} w E h v j =
  ⟦ model (NG.roundˡ s isFloatˢ reluB n c d (widths (WideNet.φ w)) (WideNet.K w)
                     (widths (WideNet.ρ w)) k) ⟧
    ((fromEdges n c E , fromTuple n d h) , roundP n c d w) (v , j)

⟦⟧ᴿ-link : ∀ n c d {k Dφ} (w : WideNet (c ℕ.+ d) k Dφ) E h v j →
           ⟦ n ⟧ᴿ c d w E h v j ≈ stepʷ c w n E h (toℕ v) (toℕ j)
⟦⟧ᴿ-link n c d w E h v j =
  round-link n c d w (Surface.Linalg.var (Surface.Linalg.there Surface.Linalg.here))
             (Surface.Linalg.var Surface.Linalg.here) _ E h (λ _ _ _ → refl) (λ _ _ → refl)
             (PMatch-refl n c d (WideNet.φ w)) (RA.Match-refl (ι n) (vN n) (WideNet.ρ w)) v j

-- Relabelling the nodes by π permutes the rows of a compiled round by π.
round-relabel : ∀ n c d {k Dφ} (w : WideNet (c ℕ.+ d) k Dφ) {π} → IsPerm n π → ∀ E h v j →
                ⟦ n ⟧ᴿ c d w (relabelᴱ π E) (relabelᵀ π h) v j ≈ stepʷ c w n E h (π (toℕ v)) (toℕ j)
round-relabel n c d w {π} p E h v j =
  trans (⟦⟧ᴿ-link n c d w (relabelᴱ π E) (relabelᵀ π h) v j) (stepʷ-relabel c w n p E h (toℕ v) (toℕ j))

-- A compiled model is invariant under relabelling the nodes: the rounds
-- permute their rows and the readout sums over them.
graph-relabel : ∀ n {c d} (g : MPNNʷ c d) {π} → IsPerm n π → ∀ E h →
                ⟦ n ⟧ᴳ g (relabelᴱ π E) (relabelᵀ π h) ≈ ⟦ n ⟧ᴳ g E h
graph-relabel n g {π} p E h =
  trans (⟦⟧ᴳ-link n g (relabelᴱ π E) (relabelᵀ π h)) (trans (⟦⟧ʷᵍ-relabel g n p E h) (sym (⟦⟧ᴳ-link n g E h)))

------------------------------------------------------------------------
-- Universality

roundsʷ : ∀ {c d} → MPNNʷ c d → ℕ
roundsʷ (readoutʷ _)    = ℕ.zero
roundsʷ (roundʷ _ _ g) = ℕ.suc (roundsʷ g)

toWide-rounds : ∀ {c d} (g : MPNN c d) → roundsʷ (toWide g) ≡ rounds g
toWide-rounds (readout _)     = ≡.refl
toWide-rounds (round _ _ g)   = ≡.cong ℕ.suc (toWide-rounds g)

-- UAT.Graph.MPNN's statement, for the compiled models.
MPNN-NN : (c n : ℕ) (lE uE : Point) (d : ℕ) (l u : Point) → Set _
MPNN-NN c n lE uE d l u =
  ∀ (T : MP c n lE uE d l u) m →
  Σ[ g ∈ MPNNʷ c d ] (roundsʷ g ≡ roundsᵗ c n lE uE T ∧
    (∀ E x → _∈ᴱ[_,_] {n} {c} E lE uE → _∈ᵀ[_,_] {n} {d} x l u →
       ∣ ⟦_⟧ᵐᵖ c n lE uE T E x - ⟦ n ⟧ᴳ g E x ∣ ≤ 1/[1+ m ]))

relu-mpnn-nn : ∀ c n lE uE d l u → MPNN-NN c n lE uE d l u
relu-mpnn-nn c n lE uE d l u T m = toWide g , ≡.trans (toWide-rounds g) r≡ , within
  where
  res  = relu-mpnn isArchimedean c n lE uE d l u T m
  g    = proj₁ res
  r≡   = proj₁ (proj₂ res)
  within : ∀ E x → _ → _ → _
  within E x E∈ x∈ =
    ≤-respˡ-≈ (∣∣-cong (+-congˡ (-‿cong (sym (trans (⟦⟧ᴳ-link n (toWide g) E x) (⟦toWide⟧ g n E x))))))
              (proj₂ (proj₂ res) E x E∈ x∈)
