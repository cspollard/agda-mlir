{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Softmax along the fibres of an index map g : Z → T (e.g. the rows
-- of a matrix), written once for every shape, in the surface syntax:
--
--   softmax g = fun₁ λ x →
--     let′ m ≔ max[ g ] x ⨾
--     let′ e ≔ map₂ id′ (fromⁱ g) (λ a b → exp (a - b)) x m ⨾
--     map₂ id′ (fromⁱ g) (λ a t → a / t) e (sum[ g ] e)
--
-- that is:
--
--   m  = max over each fibre           reduce maxᶜ g
--   e  = exp (x - m ∘ g)               map, broadcasting m along g
--   s  = sum of e over each fibre      reduce sumᶜ g ∘ map …
--   y  = e / s ∘ g                     map, broadcasting s along g
--
-- Subtracting the maximum keeps exp from overflowing; in exact real
-- arithmetic it does not change the result.  m and e are let-bound, so
-- each is computed once: four generics.
--
-- softmaxPF is the same program written point-free (as before the
-- front end existed): there ⟨_,_⟩ cannot share, so m and e are each
-- computed twice.  softmax≡softmaxPF: they mean the same, by refl, in
-- every model.
------------------------------------------------------------------------

module NN.Softmax where

open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using (List; []; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Linear.Index hiding (⟦_⟧)
open import Linear.Index.Affine using (idᵃ; fromⁱ)
open import Signature.Arith using (S; isFloat)
open import Signature.Real using (Body)
import Signature.Real as Re
open import Signature.Linalg
import Syntax.Free Body as B
import Syntax.Free Linalg as F
open F using (_⇒_)

module PointFree (s : Scalar) .(fl : True (isFloat s)) where

  -- exp (a₀ - a₁)
  expSub : S s × (S s × 𝟙) B.⇒ S s
  expSub = B.gen (inj₂ (Re.exp s {fl})) B.∘ B.gen (inj₂ (Re.sub s {fl})) B.∘ B.⟨ B.π₁ , B.π₁ B.∘ B.π₂ ⟩

  -- a₀ / a₁
  divide : S s × (S s × 𝟙) B.⇒ S s
  divide = B.gen (inj₂ (Re.div s {fl})) B.∘ B.⟨ B.π₁ , B.π₁ B.∘ B.π₂ ⟩

  softmaxPF : ∀ {Z T} (g : Z ⇒ⁱ T) → .(True (distinct (results g))) →
              Ins (Z ∷ []) s ⇒ Tsr Z s
  softmaxPF {Z} {T} g d =
    F.gen (map s (idᵃ Z ∷ fromⁱ g ∷ []) divide) F.∘ F.⟨ e , F.⟨ total , F.! ⟩ ⟩
    where
      x : Ins (Z ∷ []) s ⇒ Tsr Z s
      x = F.π₁

      m : Ins (Z ∷ []) s ⇒ Tsr T s
      m = F.gen (reduce s maxᶜ g {both fl d}) F.∘ x

      shifted : Ins (Z ∷ []) s ⇒ Ins (Z ∷ T ∷ []) s
      shifted = F.⟨ x , F.⟨ m , F.! ⟩ ⟩

      e : Ins (Z ∷ []) s ⇒ Tsr Z s
      e = F.gen (map s (idᵃ Z ∷ fromⁱ g ∷ []) expSub) F.∘ shifted

      total : Ins (Z ∷ []) s ⇒ Tsr T s
      total = (F.gen (reduce s sumᶜ g {d}) F.∘ F.gen (map s (idᵃ Z ∷ fromⁱ g ∷ []) expSub)) F.∘ shifted

  -- The textbook form, without the max: exp x / Σ_fibre exp x.  Equal
  -- to softmaxPF in every lawful model (NN.Softmax.Stable), but it
  -- overflows for large x in floats; softmaxPF is the stable form.
  expB : S s × 𝟙 B.⇒ S s
  expB = B.gen (inj₂ (Re.exp s {fl})) B.∘ B.π₁

  softmaxNaive : ∀ {Z T} (g : Z ⇒ⁱ T) → .(True (distinct (results g))) →
                 Ins (Z ∷ []) s ⇒ Tsr Z s
  softmaxNaive {Z} {T} g d =
    F.gen (map s (idᵃ Z ∷ fromⁱ g ∷ []) divide) F.∘ F.⟨ e , F.⟨ total , F.! ⟩ ⟩
    where
      e : Ins (Z ∷ []) s ⇒ Tsr Z s
      e = F.gen (map s (idᵃ Z ∷ []) expB)

      total : Ins (Z ∷ []) s ⇒ Tsr T s
      total = F.gen (reduce s sumᶜ g {d}) F.∘ e

open PointFree public using (softmaxPF; softmaxNaive)

------------------------------------------------------------------------
-- In the surface syntax

import Surface.Linalg as Su
open Su using (fun₁; let′; map₂; sum[_]; max[_]; id′)

module _ (s : Scalar) .(fl : True (isFloat s)) where
  open Su.Float s fl using (exp; _-_; _/_)

  -- In any context, for use inside layers (NN.Attention): x, m and e are
  -- bound with `bind` (a layer's context is abstract, so `let′`'s
  -- variables do not compute); x is bound first, so no weakening by
  -- hand is needed and the entry law (NN.Softmax.Stable) is direct.
  softmaxᵗ : ∀ {Γ Z T} (g : Z ⇒ⁱ T) → .(True (distinct (results g))) →
             Su.Tm Γ (Tsr Z s) → Su.Tm Γ (Tsr Z s)
  softmaxᵗ g d x =
    Su.bind x                                                                       -- x
    (Su.bind (max[ g ] {both fl d} (Su.var Su.here))                                -- m
    (Su.bind (map₂ id′ (fromⁱ g) (λ a b → exp (a - b)) (Su.var (Su.there Su.here)) (Su.var Su.here)) -- e
      (map₂ id′ (fromⁱ g) (λ a t → a / t) (Su.var Su.here) (sum[ g ] {d} (Su.var Su.here)))))

  softmax : ∀ {Z T} (g : Z ⇒ⁱ T) → .(True (distinct (results g))) → Tsr Z s ⇒ Tsr Z s
  softmax g d = fun₁ λ x →
    let′ m ≔ max[ g ] {both fl d} x ⨾
    let′ e ≔ map₂ id′ (fromⁱ g) (λ a b → exp (a - b)) x m ⨾
    map₂ id′ (fromⁱ g) (λ a t → a / t) e (sum[ g ] {d} e)

------------------------------------------------------------------------
-- The two agree in every model, by computation.

open import Algebra.Bundles.Raw using (RawSemiring)
open import Signature.Real using (RealOps)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Level using (lift)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)

module _ {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R) where
  open Reference R ops using (⟦_⟧)

  softmax≡softmaxPF : ∀ s .(fl : True (isFloat s)) {Z T} (g : Z ⇒ⁱ T) .(d : True (distinct (results g))) x →
                      ⟦ softmax s fl g d ⟧ x ≡ ⟦ softmaxPF s fl g d ⟧ (x , lift tt)
  softmax≡softmaxPF s fl g d x = refl
