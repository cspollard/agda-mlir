{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The linear signature of the Linalg generators (ADPlan.md, Stage 2):
-- the linear maps that the derivatives of map, reduce, mapReduce and
-- scatter are built from.  Each reads the primal inputs of its
-- generator; the tangent of a tensor type is AD.Tan's (the tensor at a
-- float scalar, the zero object at the others), so no generator needs
-- a side condition, and at an integer scalar each is the zero map.
--
--   lmap s fs b      the tangent of `map s fs b`: at the primal inputs
--                    xs, the direction vs goes to
--                      z ↦ T b (xs at z) (vs at z)
--                    where T b is the forward derivative of the scalar
--                    body (AD.Forward.Body)
--   lreduce s g      sum over the fibres of g (linear: no primal input)
--   lscatter s g     sum over the fibres of an affine g (scatterᵃ)
--   lmask s g        at primal (x , y), v ↦ z ↦ share z · v z, where
--                    share is [x z ≥ y (g z)] over the number of
--                    maximisers in z's fibre (AD.Share): the tangent of
--                    a max reduction y = max_g x sums these
--
-- Stage 3 adds the generators the transposes need (the transposes are
-- AD.Linalg.Lin.Transpose, their adjoint laws AD.Linalg.Lin.Adjoint):
--
--   lgather s g      v ↦ z ↦ v (g z), the broadcast along an affine g:
--                    the transpose of lscatter g, and (through fromⁱ) of
--                    lreduce g.  It reads no primal value, which is why
--                    it is a generator and not an `lmap` with body π₁
--                    (that would read a tensor that is not in the
--                    context of lreduce).
--   ltrans s fs b    at the primal inputs xs, the cotangent w of the map
--                    goes to the cotangent of every input i,
--                      t ↦ Σ_{z : fᵢ z = t} (∂ᵢ b (xs at z) · w z),
--                    the weighted scatter; the weights are those of the
--                    transpose of the body's linear part, (tan b)ᵀ.  One
--                    generator for all the inputs, so no position index.
--                    It is the transpose of lmap, and lmap its transpose.
------------------------------------------------------------------------

module AD.Linalg.Lin where

open import Syntax.Ty
open import Syntax.Lin.Obj
open import AD.Tan using (TanO)
open import Signature.Arith using (S)
open import Signature.Real using (Body)
open import Signature.Linalg
open import Linear.Index using (_⇒ⁱ_)
open import Linear.Index.Affine using (_⇒ᵃ_)
import Syntax.Free Body as B

data ΛL : Obj → LObj Ty → LObj Ty → Set where
  lmap     : ∀ s {Z Ss} (fs : Maps Z Ss) (b : Args Ss s B.⇒ S s) →
             ΛL (Ins Ss s) (TanO (Ins Ss s)) (TanO (Tsr Z s))
  lreduce  : ∀ s {Z T} (g : Z ⇒ⁱ T) → ΛL 𝟙 (TanO (Tsr Z s)) (TanO (Tsr T s))
  lscatter : ∀ s {Z T} (g : Z ⇒ᵃ T) → ΛL 𝟙 (TanO (Tsr Z s)) (TanO (Tsr T s))
  lmask    : ∀ s {Z T} (g : Z ⇒ⁱ T) → ΛL (Tsr Z s × Tsr T s) (TanO (Tsr Z s)) (TanO (Tsr Z s))
  lgather  : ∀ s {Z T} (g : Z ⇒ᵃ T) → ΛL 𝟙 (TanO (Tsr T s)) (TanO (Tsr Z s))
  ltrans   : ∀ s {Z Ss} (fs : Maps Z Ss) (b : Args Ss s B.⇒ S s) →
             ΛL (Ins Ss s) (TanO (Tsr Z s)) (TanO (Ins Ss s))

ΛLSig : LinSig
ΛLSig = record { Base = Ty ; Λ = ΛL }
