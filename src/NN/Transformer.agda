{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Transformer blocks (PLAN.md §4, "Set, graph and attention models",
-- step 6), as in Yun et al. (UAT.md §7.4): residual self-attention and
-- a residual feed-forward network on the rows, with an optional learned
-- positional encoding.  No layer norm in the blocks (Yun et al. omit
-- it); NN.LayerNorm is a separate layer.
--
--   residual l      x ↦ x + l x               (x bound once)
--   posEnc n d      x ↦ x + P                 P : n × d learned
--   ffn n d w       dense d → w, ReLU, dense w → d on the n rows
--                   (NN.Stack, so UAT.Link.ActRows applies)
--   block H k w     residual attention ▹ residual ffn
--   blocks L        L blocks in sequence
--   transformer     posEnc ▹ blocks L
--
-- The attention is NN.Attention's (its entry laws are NN.Attention.Laws).
------------------------------------------------------------------------

module NN.Transformer where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using ([]; _∷_)

open import Syntax.Ty using (Obj; Scalar; 𝟙; _×_)
open import Linear.Index using (ι; _⊗_)
open import Signature.Arith using (isFloat)
open import Signature.Linalg using (Tsr)
import Surface.Linalg
open import Surface.Linalg
  using (Tm; _,_; fst; snd; bind; var; here; map₂; id′; _+_; Body₁; lit)
open import NN.MLP using (Batch)
open import NN.Layer using (Layer; Par; fwd; init; _▹_)
import NN.Random as Rnd
import Syntax.Free Rnd.LI as FR
import NN.Stack as St
open import NN.Attention using (attention)
open import Data.Nat.Base using () renaming (_*_ to _·_)

module _ (s : Scalar) .(fl : True (isFloat s)) where

  -- x + l x, with x (and p) computed once.
  residual : ∀ {Z} → Layer (Tsr Z s) (Tsr Z s) → Layer (Tsr Z s) (Tsr Z s)
  residual l = record
    { Par  = Par l
    ; fwd  = λ x p → bind (x , p) (map₂ id′ id′ (λ a b → a + b) (fst (var here)) (fwd l (fst (var here)) (snd (var here))))
    ; init = init l
    }

  -- A learned positional encoding, added to the rows.
  posEnc : ∀ n d → Layer (Batch n d s) (Batch n d s)
  posEnc n d = record
    { Par  = Batch n d s
    ; fwd  = λ x p → map₂ id′ id′ (λ a b → a + b) x p
    ; init = Rnd.he (ι n ⊗ ι d) s {fl} d
    }

  reluB : Body₁ s
  reluB a = Surface.Linalg.max {fl = fl} a (lit 0)

  -- The feed-forward network on the n rows: d → w → d, with ReLU between.
  ffn : ∀ n d w → Layer (Batch n d s) (Batch n d s)
  ffn n d w = St.stackᶻ s fl reluB (ι n) (λ _ _ → _) d (w ∷ []) d

  -- One block.
  block : ∀ n d H k w → Layer (Batch n d s) (Batch n d s)
  block n d H k w = residual (attention s fl n d H k) ▹ residual (ffn n d w)

  idᴸ : ∀ {A} → Layer A A
  idᴸ = record { Par = 𝟙 ; fwd = λ x _ → x ; init = FR.! }

  blocks : ℕ → ∀ n d H k w → Layer (Batch n d s) (Batch n d s)
  blocks zero    n d H k w = idᴸ
  blocks (suc L) n d H k w = block n d H k w ▹ blocks L n d H k w

  -- Positional encoding, then L blocks.
  transformer : ℕ → ∀ n d H k w → Layer (Batch n d s) (Batch n d s)
  transformer L n d H k w = posEnc n d ▹ blocks L n d H k w
