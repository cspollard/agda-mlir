{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Pointwise activations as layers' functions (UAT.md, phase 7, step 10).
--
--   actᵗ f x   the scalar body f (a Body₁ s: an Agda lambda on a scalar
--              term, as map₁ takes) applied at every entry of the tensor
--              term x
--
-- NN.MLP.relu is the case f = λ a → max a (lit 0): relu x and
-- actᵗ (λ a → max a (lit 0)) x are the same term, so a layer
-- `dense ⊳ actᵗ f ▹ dense` for relu is NN.MLP's `mlp` with no change to
-- the emitted program.  UAT.Link.ActMLP and UAT.Link.ActDeep prove such
-- networks equal to the mathematical ones for any f whose reference
-- semantics is an abstract σ.
------------------------------------------------------------------------

module NN.Activation where

open import Syntax.Ty using (Scalar)
open import Signature.Linalg using (Tsr)
open import Surface.Linalg using (Tm; Cx; map₁; id′; Body₁)

actᵗ : ∀ {s : Scalar} {Γ : Cx} {Z} → Body₁ s → Tm Γ (Tsr Z s) → Tm Γ (Tsr Z s)
actᵗ f x = map₁ id′ f x
