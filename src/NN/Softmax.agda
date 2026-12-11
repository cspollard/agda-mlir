{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Softmax along the fibres of an index map g : Z → T (e.g. the rows
-- of a matrix), written once for every shape:
--
--   m  = max over each fibre           reduce maxᶜ g
--   e  = exp (x - m ∘ g)               map, broadcasting m along g
--   s  = sum of e over each fibre      reduce sumᶜ g ∘ map …
--   y  = e / s ∘ g                     map, broadcasting s along g
--
-- Subtracting the maximum keeps exp from overflowing; in exact real
-- arithmetic it does not change the result.  The sum is written as
-- reduce ∘ map, which the proven fusion pass (Signature.Linalg.Fuse)
-- turns into a single generic.
--
-- e is computed twice (for s and for y): ⟨_,_⟩ does not share work
-- (no CSE yet; see PLAN.md).
------------------------------------------------------------------------

module NN.Softmax where

open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using (List; []; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Linear.Index
open import Signature.Arith using (S; isFloat)
open import Signature.Real using (Body; sub; div; exp)
open import Signature.Linalg
import Syntax.Free Body as B
open import Syntax.Free Linalg

module _ (s : Scalar) .(fl : True (isFloat s)) where

  -- exp (a₀ - a₁)
  expSub : S s × (S s × 𝟙) B.⇒ S s
  expSub = B.gen (inj₂ (exp s {fl})) B.∘ B.gen (inj₂ (sub s {fl})) B.∘ B.⟨ B.π₁ , B.π₁ B.∘ B.π₂ ⟩

  -- a₀ / a₁
  divide : S s × (S s × 𝟙) B.⇒ S s
  divide = B.gen (inj₂ (div s {fl})) B.∘ B.⟨ B.π₁ , B.π₁ B.∘ B.π₂ ⟩

  softmax : ∀ {Z T} (g : Z ⇒ⁱ T) → .(True (distinct (results g))) →
            Ins (Z ∷ []) s ⇒ Tsr Z s
  softmax {Z} {T} g d =
    gen (map s (idⁱ Z ∷ g ∷ []) divide) ∘ ⟨ e , ⟨ total , ! ⟩ ⟩
    where
      x : Ins (Z ∷ []) s ⇒ Tsr Z s
      x = π₁

      m : Ins (Z ∷ []) s ⇒ Tsr T s
      m = gen (reduce s maxᶜ g {both fl d}) ∘ x

      shifted : Ins (Z ∷ []) s ⇒ Ins (Z ∷ T ∷ []) s
      shifted = ⟨ x , ⟨ m , ! ⟩ ⟩

      e : Ins (Z ∷ []) s ⇒ Tsr Z s
      e = gen (map s (idⁱ Z ∷ g ∷ []) expSub) ∘ shifted

      total : Ins (Z ∷ []) s ⇒ Tsr T s
      total = (gen (reduce s sumᶜ g {d}) ∘ gen (map s (idⁱ Z ∷ g ∷ []) expSub)) ∘ shifted
