{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A toy scalar signature (f32 add/mul/literals): its generators,
-- their reference semantics over any raw semiring, and their MLIR.
------------------------------------------------------------------------

module Signature.Arith where

open import Algebra.Bundles.Raw using (RawSemiring)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (_++_)

open import Syntax.Ty
open import Syntax.Sig using (Sig)

F32 : Obj
F32 = ‵ scalar f32

data Arith : Sig where
  addf mulf : Arith (F32 ⊗ F32) F32
  constf    : ℕ → Arith 𝟙 F32

------------------------------------------------------------------------
-- Reference semantics of the generators, over a raw semiring.

module Reference {c ℓ} (R : RawSemiring c ℓ) where
  open RawSemiring R
  open import Semantics.Reference R using (RefCC; ⟦_⟧ᵀ; fromℕ)
  open import Syntax.Free.Universal Arith RefCC ⟦_⟧ᵀ public
    using (Gens; ⟦_⟧ₒ; module Interpret)

  ⟦_⟧ᴳ : Gens
  ⟦ addf     ⟧ᴳ (x , y) = x + y
  ⟦ mulf     ⟧ᴳ (x , y) = x * y
  ⟦ constf n ⟧ᴳ _       = fromℕ n

  -- ⟦_⟧, ⟦⟧-resp-≈, ⟦_⟧F (the functor), ⟦⟧-isCartesian, ⟦⟧-unique, …
  open Interpret ⟦_⟧ᴳ public

------------------------------------------------------------------------
-- MLIR emission of the generators.

open import Codegen.Emit using (EmitGen; fresh; line; return; _>>=_)

emitArith : EmitGen Arith
emitArith addf (x , y) =
  fresh >>= λ r → line (r ++ " = arith.addf " ++ x ++ ", " ++ y ++ " : f32") >>= λ _ → return r
emitArith mulf (x , y) =
  fresh >>= λ r → line (r ++ " = arith.mulf " ++ x ++ ", " ++ y ++ " : f32") >>= λ _ → return r
emitArith (constf n) _ =
  fresh >>= λ r → line (r ++ " = arith.constant " ++ show n ++ ".0 : f32") >>= λ _ → return r
