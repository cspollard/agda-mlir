{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Einsum by named axes as a linalg generator.
--
--   einsumˢ s "ij,jk->ik" (('i' , m) ∷ ('j' , n) ∷ ('k' , p) ∷ [])
--     : Linalg (Ins (ι m ⊗ ι n ∷ ι n ⊗ ι p ∷ []) s) (Tsr (ι m ⊗ ι p) s)
--
-- is one sum-of-products mapReduce over Out ⊗ Red, with output map
-- π₁ⁱ and the index maps planned by Linear.Einsum.Spec.  It is generic
-- in the sizes.  einsum s spec Ss takes closed operand shapes instead
-- and reads the sizes off them.  Each side condition is one decidable
-- check, solved by computation.  What it computes:
-- Signature.Linalg.Einsum.Laws.
------------------------------------------------------------------------

module Signature.Linalg.Einsum where

open import Data.Bool.Base using (Bool; true; false; _∧_) renaming (T to True)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Properties using (≡-dec)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.String.Base using (String)
open import Data.Sum.Base using (inj₁)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; isYes)

open import Syntax.Ty
open import Syntax.DecEq using (_≟ᴾ_)
open import Linear.Index using (Prod; _⊗_; π₁ⁱ)
open import Linear.Index.Affine using (fromⁱ)
import Linear.Einsum.Spec as Spec
open Spec using (Sizes; plan; inShapes; outShape; redShape; envOf; outInInputs)
open import Signature.Arith as Ar using (S)
open import Signature.Linalg as La using (Linalg; Ins; Args; Tsr; sumᶜ; validMapReduce; mapReduce)
open import Signature.Real using (Body)
import Syntax.Free Body as A

toMaps : ∀ {Z Ss} → Spec.Maps Z Ss → La.Maps Z Ss
toMaps Spec.[]       = La.[]
toMaps (f Spec.∷ fs) = fromⁱ f La.∷ toMaps fs

-- The product of the operands (1 for none).
prodBody : ∀ s Ss → Args Ss s A.⇒ S s
prodBody s []           = A.gen (inj₁ (Ar.const s 1)) A.∘ A.!
prodBody s (_ ∷ [])     = A.π₁
prodBody s (_ ∷ S ∷ Ss) = A.gen (inj₁ (Ar.mul s)) A.∘ A.⟨ A.π₁ , prodBody s (S ∷ Ss) A.∘ A.π₂ ⟩

recompute : ∀ b → .(True b) → True b
recompute true _ = tt

private
  fromJ : ∀ {X : Set} {f : X → Bool} (m : Maybe X) → .(True (maybe′ f false m)) → X
  fromJ (just x) _ = x
  fromJ nothing  ()

  validJ : ∀ {X : Set} {f : X → Bool} (m : Maybe X) .(ok : True (maybe′ f false m)) → True (f (fromJ m ok))
  validJ {f = f} (just x) ok = recompute (f x) ok
  validJ nothing ()

valid : ∀ s {O R Ss} → Spec.Maps (O ⊗ R) Ss → Bool
valid s fs = validMapReduce s sumᶜ (toMaps fs) π₁ⁱ

------------------------------------------------------------------------
-- Sized

Okˢ : Scalar → String → Sizes → Bool
Okˢ s spec env = maybe′ (valid s) false (plan spec env)

-- The index maps, given the side condition.
planOf : ∀ s spec env .(ok : True (Okˢ s spec env)) →
         Spec.Maps (outShape spec env ⊗ redShape spec env) (inShapes spec env)
planOf s spec env ok = fromJ (plan spec env) ok

einsumˢ : ∀ s (spec : String) (env : Sizes) → .{ok : True (Okˢ s spec env)} →
          Linalg (Ins (inShapes spec env) s) (Tsr (outShape spec env) s)
einsumˢ s spec env {ok} =
  mapReduce s sumᶜ (toMaps (planOf s spec env ok)) π₁ⁱ (prodBody s (inShapes spec env))
    {validJ (plan spec env) ok}

------------------------------------------------------------------------
-- Closed shapes

private
  viaEq : ∀ {s b T} {Ss′ Ss : List Prod} (d : Dec (Ss′ ≡ Ss)) → .(True (isYes d ∧ b)) →
          (.(True b) → Linalg (Ins Ss′ s) T) → Linalg (Ins Ss s) T
  viaEq (yes refl) ok k = k ok
  viaEq (no _)     ()

Ok : Scalar → String → List Prod → Bool
Ok s spec Ss = isYes (≡-dec _≟ᴾ_ (inShapes spec (envOf spec Ss)) Ss) ∧ (outInInputs spec ∧ Okˢ s spec (envOf spec Ss))

outShapeOf : String → List Prod → Prod
outShapeOf spec Ss = outShape spec (envOf spec Ss)

einsum : ∀ s (spec : String) Ss → .{True (Ok s spec Ss)} → Linalg (Ins Ss s) (Tsr (outShapeOf spec Ss) s)
einsum s spec Ss {ok} =
  viaEq (≡-dec _≟ᴾ_ (inShapes spec (envOf spec Ss)) Ss) ok
        (λ ok′ → einsumˢ s spec (envOf spec Ss) {second (outInInputs spec) ok′})
  where
  second : ∀ a {b} → .(True (a ∧ b)) → True b
  second true  p = recompute _ p
  second false ()
