{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The semantics of the Linalg linear generators ΛL in any lawful model
-- (ADPlan.md, Stages 2 and 3), shared by the forward theorem
-- (AD.Linalg.Lin.Correct) and the transpose theorem
-- (AD.Linalg.Lin.Adjoint).
--
-- A linear generator is read as the semantic tangent Tᴳ of
-- AD.Forward.Linalg through `fromVec`/`toVec`, which turn the tangent of
-- an integer type (the zero object) into the zero tensor and back, so
-- that the cases that are the same at every float type are written once.
-- The new generators of Stage 3:
--
--   lgather s g      v ↦ z ↦ v (g z)
--   ltrans s fs b    at xs, a cotangent w of the map goes, for each
--                    input i, to the scatter through fᵢ of the weights
--                      z ↦ (the i-th component of (tan b)ᵀ at xs z, w z)
--                    where (tan b)ᵀ is the transpose of the body's
--                    linear part (AD.Body.Lin.Adjoint.Sem).
--
-- The only domain is that of lmap and ltrans: the body's linear part at
-- every iteration point (a division needs a divisor apart from 0).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Linalg.Lin.Semantics {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Bool.Base using () renaming (T to True)
import Data.List.Base as List
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
import Data.Unit.Base as U
open import Level using (lift; _⊔_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)

open import Syntax.Ty
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉; _⊕_)
open import Syntax.Lin.Space using (module Vec)
open import Signature.Arith using (S; isFloat)
open import Signature.Real using (Body)
import Syntax.Free Body as B
open import Signature.Linalg
open import Linear.Index using (P)
import Linear.Index as I
open import Linear.Index.Affine using (⟦_⟧ᵃ)
import Linear.Einsum.Base
open import AD.Tan using (Tan; TanSig; TanO)
open import AD.Linalg.Lin
open import AD.Body.Lin.Tangent using () renaming (tan to tanᴮ)
open import Syntax.Free Linalg hiding (Δ)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car)
module LR = Signature.Linalg.Reference Raw ops
open import AD.Share Raw ops using (share)
module BR = Signature.Real.Reference Raw ops
import AD.Forward.Body Rs ops s₀ law as FB
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K; zeroᵇ) renaming (module Sem to BSem)
open import AD.Body.Lin using (ΛBSig) renaming (Λᵀ to Λᵀᴮ)
open Vec K Ty space using (Vec)
import Syntax.Lin.Model Linalg ΛLSig K space ⟦_⟧ᵀ as Mod
import Syntax.Lin.Dagger Body ΛBSig as BD
open BD.Transpose Λᵀᴮ using (_ᵀ)
import Syntax.Lin.Simplify Body ΛBSig as BSimp
open BSimp.Transposeˢ Λᵀᴮ using (_ᵀˢ)

module Sm s = Semiring (Rs s)
module O = RealOps ops

------------------------------------------------------------------------
-- Tangent vectors of a float type are the type, of an integer type
-- nothing: read one as a value, write a value as one.

fromVec : ∀ s t → Vec (TanSig s t) → ⟦ t ⟧ᵀ
fromVec f32   t v = v
fromVec f64   t v = v
fromVec i1    t _ = zeroᵇ t
fromVec i32   t _ = zeroᵇ t
fromVec i64   t _ = zeroᵇ t
fromVec index t _ = zeroᵇ t

toVec : ∀ s t → ⟦ t ⟧ᵀ → Vec (TanSig s t)
toVec f32   t w = w
toVec f64   t w = w
toVec i1    t _ = tt
toVec i32   t _ = tt
toVec i64   t _ = tt
toVec index t _ = tt

fromVec-toVec : ∀ s t .(fl : True (isFloat s)) (w : ⟦ t ⟧ᵀ) → fromVec s t (toVec s t w) ≡ w
fromVec-toVec f32   t _ w = refl
fromVec-toVec f64   t _ w = refl
fromVec-toVec i1    t ()
fromVec-toVec i32   t ()
fromVec-toVec i64   t ()
fromVec-toVec index t ()

toVec-fromVec : ∀ s t .(fl : True (isFloat s)) (v : Vec (TanSig s t)) → toVec s t (fromVec s t v) ≡ v
toVec-fromVec f32   t _ v = refl
toVec-fromVec f64   t _ v = refl
toVec-fromVec i1    t ()
toVec-fromVec i32   t ()
toVec-fromVec i64   t ()
toVec-fromVec index t ()

-- At one entry of a tensor.
fvt : ∀ s Q .(fl : True (isFloat s)) (w : ⟦ tensor Q s ⟧ᵀ) (z : P Q) →
      fromVec s (tensor Q s) (toVec s (tensor Q s) w) z ≡ w z
fvt s Q fl w z = cong (λ f → f z) (fromVec-toVec s (tensor Q s) fl w)

-- The entries of the direction's inputs at an iteration point.
gatherT : ∀ s {Z Ss} → Maps Z Ss → Vec (TanO (Ins Ss s)) → P Z → LR.⟦ Args Ss s ⟧ₒ
gatherT s []       _       z = lift U.tt
gatherT s (f ∷ fs) (v , u) z = fromVec s _ v (⟦ f ⟧ᵃ z) , gatherT s fs u z

-- The scalars of a body's arguments, as tangents and back.
fromVecA : ∀ s Ss → Vec (TanO (Args Ss s)) → LR.⟦ Args Ss s ⟧ₒ
fromVecA s List.[]       _       = lift U.tt
fromVecA s (_ List.∷ Ss) (v , u) = fromVec s (scalar s) v , fromVecA s Ss u

toVecA : ∀ s Ss → LR.⟦ Args Ss s ⟧ₒ → Vec (TanO (Args Ss s))
toVecA s List.[]       _        = tt
toVecA s (_ List.∷ Ss) (x , xs) = toVec s (scalar s) x , toVecA s Ss xs

-- The weights of the transposed map: the cotangent w at z, as a
-- tangent of the body's output.
weight : ∀ s {Z} → Vec (TanO (Tsr Z s)) → P Z → Vec (TanO (S s))
weight s {Z} w z = toVec s (scalar s) (fromVec s (tensor Z s) w z)

-- The contribution of the body at z to the cotangents of its inputs.
contrib : ∀ s {Z} Ss → Maps Z Ss → (b : Args Ss s B.⇒ S s) →
          LR.⟦ Ins Ss s ⟧ₒ → Vec (TanO (Tsr Z s)) → P Z → LR.⟦ Args Ss s ⟧ₒ
contrib s Ss fs b xs w z =
  fromVecA s Ss (BSem.⟦ (tanᴮ b) ᵀˢ ⟧ˡ (LR.gatherAll fs xs z) (weight s w z))

-- The scatter of the contributions to each input through its map.
scatterIns : ∀ s {Z Ss} → Maps Z Ss → (P Z → LR.⟦ Args Ss s ⟧ₒ) → Vec (TanO (Ins Ss s))
scatterIns s []             c = tt
scatterIns s (_∷_ {S = Q} f fs) c =
  toVec s (tensor Q s) (Linear.Einsum.Base.scatterᶠ (Raw s) ⟦ f ⟧ᵃ (λ z → proj₁ (c z)))
  , scatterIns s fs (λ z → proj₂ (c z))

------------------------------------------------------------------------
-- The semantics of the linear generators: Tᴳ of AD.Forward.Linalg

⟦_⟧ᴸ : ∀ {A X Y} → ΛL A X Y → LR.⟦ A ⟧ₒ → Vec X → Vec Y
⟦ lmap s {Z} fs b ⟧ᴸ xs u =
  toVec s (tensor Z s) (λ z → FB.T b (LR.gatherAll fs xs z) (gatherT s fs u z))
⟦ lreduce s {Z} {T} g ⟧ᴸ _ u =
  toVec s (tensor T s) (LR.combine s sumᶜ g (fromVec s (tensor Z s) u))
⟦ lscatter s {Z} {T} g ⟧ᴸ _ u =
  toVec s (tensor T s) (Linear.Einsum.Base.scatterᶠ (Raw s) ⟦ g ⟧ᵃ (fromVec s (tensor Z s) u))
⟦ lmask s {Z} {T} g ⟧ᴸ (x , y) u =
  toVec s (tensor Z s) (λ z → Sm._*_ s (share s g x y z) (fromVec s (tensor Z s) u z))
⟦ lgather s {Z} {T} g ⟧ᴸ _ u =
  toVec s (tensor Z s) (λ z → fromVec s (tensor T s) u (⟦ g ⟧ᵃ z))
⟦ ltrans s fs b ⟧ᴸ xs u = scatterIns s fs (contrib s _ fs b xs u)

-- The domain of a generator: that of the body's linear part at every
-- iteration point, for the map and its transpose the weighted scatter
-- (a division needs a divisor apart from 0); nothing else has one.
Defᴸ : ∀ {A X Y} → ΛL A X Y → LR.⟦ A ⟧ₒ → Set ℓ₂
Defᴸ (lmap s fs b)   xs = ∀ z → BSem.DefL (tanᴮ b) (LR.gatherAll fs xs z)
Defᴸ (ltrans s fs b) xs = ∀ z → BSem.DefL (tanᴮ b) (LR.gatherAll fs xs z)
Defᴸ _               _  = ⊤

module Sem = Mod.Semantics LR.⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ
