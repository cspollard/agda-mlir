{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Message passing on graphs (PLAN.md §4, "Set, graph and attention
-- models", step 4), as layers.
--
-- Inputs: edge features E : Tsr ((ι n ⊗ ι n) ⊗ ι c), E(v, w, ·) the
-- feature of the edge between v and w, and node states
-- h : Batch n d = Tsr (ι n ⊗ ι d).  A round has three stages:
--
--   φ     on the messages (w, v) ↦ cat (E v w) (h w), a batch of shape
--         ι n ⊗ ι n.  Its first dense layer is split,
--             W_E · E(v, w) + W_h · h(w) + b,
--         with E read transposed and h broadcast along v by index maps
--         (no concatenation), then an optional stack (NN.Stack) on
--         the batch shape ι n ⊗ ι n.
--   Σ_w   NN.Aggregate.aggregate on the message tensor (w, v, k):
--         the same operator as the sum of NN.Set, here over the first
--         axis of a tensor that has a node axis as well.
--   ρ     a stack on the batch ι n of nodes, k outputs.
--
--   roundˡ        the layer (E × h) ↦ new states in Batch n k
--   _⋙_, onSnd    rounds in sequence, with E passed along; a layer on
--                 the states alone, ignoring E
--   graphNet      R rounds, then NN.Set's deepSet over the nodes
--
-- Laws: msgˡ-entry, aggregateᵐ-entry (each stage entry by entry);
-- UAT.Link.Graph proves the whole round equal to UAT.Net.Graph's.
------------------------------------------------------------------------

module NN.Graph where

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_)

open import Syntax.Ty using (Obj; Scalar; _×_)
open import Linear.Index using (Prod; ι; _⊗_; π₁ⁱ; π₂ⁱ; _∘ⁱ_)
  renaming (_,_ to _,ⁱ_)
open import Linear.Index.Affine using (fromⁱ)
open import Signature.Arith using (isFloat)
open import Signature.Linalg using (Tsr; module Reference)
open import Signature.Real using (RealOps)
open import Surface.Linalg
  using (Tm; Cx; Body₁; fst; snd; map₁; map₃; id′; _+_; compile; ⟪_⟫)
open import NN.Layer using (Layer; Par; fwd; _▹_; _⊳_; zerosᴿ)
open import NN.MLP using (Batch)
open import NN.Activation using (actᵗ)
open import NN.Aggregate using (aggregate)
import NN.Aggregate as Agg
import NN.Stack as St
import NN.Random as Rnd
import Syntax.Free Rnd.LI as FR

-- Edge features of an n-node graph with c features per edge.
Edge : ℕ → ℕ → Scalar → Obj
Edge n c s = Tsr ((ι n ⊗ ι n) ⊗ ι c) s

-- Messages: a batch of shape ι n ⊗ ι n (w, v) with features k.
Msg : ℕ → ℕ → Scalar → Obj
Msg n k s = Tsr ((ι n ⊗ ι n) ⊗ ι k) s

-- The weights of the split first layer: W_E (c × a) and W_h (d × a),
-- and the bias b (a).
Split : ℕ → ℕ → ℕ → Scalar → Obj
Split c d a s = (Tsr (ι c ⊗ ι a) s × Tsr (ι d ⊗ ι a) s) × Tsr (ι a) s

-- Valid for the batch shape ι n ⊗ ι n, and for the aggregation.
vZ : ∀ n → St.Valid (ι n ⊗ ι n)
vZ n _ _ = _

vA : ∀ n K → Agg.Valid n (ι n ⊗ ι K)
vA n K = _

module _ {s : Scalar} {Γ : Cx} {n : ℕ} where

  -- E read transposed: (w, v, j) ↦ E(v, w, j).
  transE : ∀ {c} → Tm Γ (Edge n c s) → Tm Γ (Tsr ((ι n ⊗ ι n) ⊗ ι c) s)
  transE E = map₁ (fromⁱ ((π₂ⁱ ∘ⁱ π₁ⁱ ,ⁱ π₁ⁱ ∘ⁱ π₁ⁱ) ,ⁱ π₂ⁱ)) (λ a → a) E

  -- h broadcast along v: (w, v, j) ↦ h(w, j).
  bcastH : ∀ {d} → Tm Γ (Batch n d s) → Tm Γ (Tsr ((ι n ⊗ ι n) ⊗ ι d) s)
  bcastH h = map₁ (fromⁱ (π₁ⁱ ∘ⁱ π₁ⁱ ,ⁱ π₂ⁱ)) (λ a → a) h

  -- The split first layer: W_E · E(v, w) + W_h · h(w) + b.
  splitᵗ : ∀ {c d a} → Tm Γ (Edge n c s) → Tm Γ (Batch n d s) → Tm Γ (Split c d a s) →
           Tm Γ (Tsr ((ι n ⊗ ι n) ⊗ ι a) s)
  splitᵗ E h p =
    map₃ id′ id′ (fromⁱ π₂ⁱ) (λ x y z → x + y + z)
         (St.sumᶻ (vZ n) (transE E) (fst (fst p)))
         (St.sumᶻ (vZ n) (bcastH h) (snd (fst p)))
         (snd p)

  -- (w, (v, k)) ↦ ((w, v), k): the message tensor with the node axis first.
  reassoc : ∀ {k} → Tm Γ (Msg n k s) → Tm Γ (Tsr (ι n ⊗ ι n ⊗ ι k) s)
  reassoc x = map₁ (fromⁱ ((π₁ⁱ ,ⁱ π₁ⁱ ∘ⁱ π₂ⁱ) ,ⁱ π₂ⁱ ∘ⁱ π₂ⁱ)) (λ a → a) x

  -- Σ_w of the messages: new (v, k).
  sumMsg : ∀ {k} → Tm Γ (Msg n k s) → Tm Γ (Batch n k s)
  sumMsg {k} x = aggregate (vA n k) (reassoc x)

module _ (s : Scalar) .(fl : True (isFloat s)) (f : Body₁ s) (n c d : ℕ) where

  -- The split first layer as a layer on (E, h).
  splitˡ : ∀ a → Layer (Edge n c s × Batch n d s) (Tsr ((ι n ⊗ ι n) ⊗ ι a) s)
  splitˡ a = record
    { Par  = Split c d a s
    ; fwd  = λ x p → splitᵗ (fst x) (snd x) p
    ; init = FR.⟨ FR.⟨ Rnd.he (ι c ⊗ ι a) s {fl} (c +ℕ d) FR.∘ FR.π₁
                     , Rnd.he (ι d ⊗ ι a) s {fl} (c +ℕ d) FR.∘ FR.π₂ ⟩ FR.∘ Rnd.split
                , zerosᴿ s (ι a) ⟩
    }

  -- φ: the split layer (to the first hidden width, or K if there is none),
  -- then the stack on the messages.
  φˡ : ∀ {D} (ws : Vec ℕ D) K → Layer (Edge n c s × Batch n d s) (Tsr ((ι n ⊗ ι n) ⊗ ι K) s)
  φˡ []        K = splitˡ K
  φˡ (w ∷ ws)  K = splitˡ w ⊳ actᵗ f ▹ St.stackᶻ s fl f (ι n ⊗ ι n) (vZ n) w ws K

  -- A round: φ, the sum over w, ρ (a stack on the batch of nodes, k outputs).
  roundˡ : ∀ {D E} (ws : Vec ℕ D) K (us : Vec ℕ E) k →
           Layer (Edge n c s × Batch n d s) (Batch n k s)
  roundˡ ws K us k = φˡ ws K ⊳ (λ x → sumMsg x) ▹ St.stackᶻ s fl f (ι n) (λ _ _ → _) K us k

-- Rounds in sequence: E is passed along.
module _ {s n c d d′} {C : Obj} where
  infixr 4 _⋙_

  _⋙_ : Layer (Edge n c s × Batch n d s) (Batch n d′ s) →
        Layer (Edge n c s × Batch n d′ s) C → Layer (Edge n c s × Batch n d s) C
  l ⋙ k = record
    { Par  = Par l × Par k
    ; fwd  = λ x p → fwd k (fst x Surface.Linalg., fwd l x (fst p)) (snd p)
    ; init = FR.⟨ NN.Layer.init l FR.∘ FR.π₁ , NN.Layer.init k FR.∘ FR.π₂ ⟩ FR.∘ Rnd.split
    }
    where import Surface.Linalg
          import NN.Layer

-- A layer on the node states alone (the readout), ignoring E.
onSnd : ∀ {s n c d} {C : Obj} → Layer (Batch n d s) C → Layer (Edge n c s × Batch n d s) C
onSnd l = record { Par = Par l ; fwd = λ x p → fwd l (snd x) p ; init = NN.Layer.init l }
  where import NN.Layer

------------------------------------------------------------------------
-- Laws

module Laws {c ℓ} (Rs : Scalar → Semiring c ℓ)
            (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) where
  open Reference (λ s → Semiring.rawSemiring (Rs s)) ops
  open import Linear.Sum.Base using (∑)
  import Linear.Shape as Sh
  open St.Laws Rs ops using (sumᶻ-entry)
  open Agg.Laws Rs ops using (aggregate-entryᵗ)

  private
    module R s = Semiring (Rs s)

  -- An entry of the split layer, for the message from w to v:
  --   Σⱼ E(v, w, j) W_E(j, k) + Σⱼ h(w, j) W_h(j, k) + b k.
  split-entry : ∀ {Γ} s {n c d a} (E : Tm Γ (Edge n c s)) (h : Tm Γ (Batch n d s))
                (p : Tm Γ (Split c d a s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) w v k →
                R._≈_ s (⟦ compile (splitᵗ E h p) ⟧ ρ ((w , v) , k))
                  (R._+_ s (R._+_ s
                     (∑ (R.rawSemiring s) (Sh.ι c)
                        (λ j → R._*_ s (⟦ compile E ⟧ ρ ((v , w) , j))
                                       (proj₁ (proj₁ (⟦ compile p ⟧ ρ)) (j , k))))
                     (∑ (R.rawSemiring s) (Sh.ι d)
                        (λ j → R._*_ s (⟦ compile h ⟧ ρ (w , j))
                                       (proj₂ (proj₁ (⟦ compile p ⟧ ρ)) (j , k)))))
                     (proj₂ (⟦ compile p ⟧ ρ) k))
  split-entry s {n} E h p ρ w v k =
    R.+-cong s (R.+-cong s (sumᶻ-entry s (vZ n) (transE E) (fst (fst p)) ρ (w , v) k)
                           (sumᶻ-entry s (vZ n) (bcastH h) (snd (fst p)) ρ (w , v) k))
               (R.refl s)

  -- An entry of the sum over w.
  sumMsg-entry : ∀ {Γ} s {n k} (x : Tm Γ (Msg n k s)) (ρ : ⟦ ⟪ Γ ⟫ ⟧ₒ) v j →
                 R._≈_ s (⟦ compile (sumMsg x) ⟧ ρ (v , j))
                         (∑ (R.rawSemiring s) (Sh.ι n) (λ w → ⟦ compile x ⟧ ρ ((w , v) , j)))
  sumMsg-entry s {n} {k} x ρ v j = aggregate-entryᵗ s n (ι n ⊗ ι k) (vA n k) (reassoc x) ρ (v , j)
