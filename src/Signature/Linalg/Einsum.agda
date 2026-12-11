{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Einsum by named axes as a linalg generator:
--
--   einsum s "ij,jk->ik" (S₁ ∷ S₂ ∷ []) : Linalg (Ins Ss s) (Tsr T s)
--
-- is mapReduce with sum, the index maps planned by Linear.Einsum.Spec
-- and the product of the operands as body (one linalg.generic).  The
-- side condition (the spec fits the shapes, and the generic is valid)
-- is one decidable check, solved by computation on closed programs.
------------------------------------------------------------------------

module Signature.Linalg.Einsum where

open import Data.Bool.Base using (Bool; true; false) renaming (T to True)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.String.Base using (String)
open import Data.Sum.Base using (inj₁)
open import Data.Unit.Base using (tt)

open import Syntax.Ty
open import Linear.Index using (Prod)
open import Linear.Einsum.Spec as Spec using (Plan; mkPlan; plan; outShape)
open import Signature.Arith as Ar using (S)
open import Signature.Linalg as La using (Linalg; Ins; Args; Tsr; sumᶜ; validMapReduce; mapReduce)
open import Signature.Real using (Body)
import Syntax.Free Body as A

private
  toMaps : ∀ {Z Ss} → Spec.Maps Z Ss → La.Maps Z Ss
  toMaps Spec.[]       = La.[]
  toMaps (f Spec.∷ fs) = f La.∷ toMaps fs

  recompute : ∀ b → .(True b) → True b
  recompute true _ = tt

-- The product of the operands (1 for none).
prodBody : ∀ s Ss → Args Ss s A.⇒ S s
prodBody s []           = A.gen (inj₁ (Ar.const s 1)) A.∘ A.!
prodBody s (_ ∷ [])     = A.π₁
prodBody s (_ ∷ S ∷ Ss) = A.gen (inj₁ (Ar.mul s)) A.∘ A.⟨ A.π₁ , prodBody s (S ∷ Ss) A.∘ A.π₂ ⟩

private
  validPlan : ∀ s {Ss T} → Plan Ss T → Bool
  validPlan s (mkPlan Z fs g) = validMapReduce s sumᶜ (toMaps fs) g

-- The side condition.
Ok : Scalar → String → List Prod → Bool
Ok s spec Ss = maybe′ (validPlan s) false (plan spec Ss)

private
  fromPlan : ∀ s Ss {T} (m : Maybe (Plan Ss T)) → .(True (maybe′ (validPlan s) false m)) →
             Linalg (Ins Ss s) (Tsr T s)
  fromPlan s Ss (just (mkPlan Z fs g)) ok =
    mapReduce s sumᶜ (toMaps fs) g (prodBody s Ss) {recompute (validMapReduce s sumᶜ (toMaps fs) g) ok}
  fromPlan s Ss nothing ()

einsum : ∀ s (spec : String) Ss → .{True (Ok s spec Ss)} → Linalg (Ins Ss s) (Tsr (outShape spec Ss) s)
einsum s spec Ss {ok} = fromPlan s Ss (plan spec Ss) ok
