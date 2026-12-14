{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Pointwise equality in the linalg reference model.
--
-- Tensors are functions, and --safe has no function extensionality,
-- so rewrites whose two sides agree only entry by entry (e.g. ones
-- that compose index maps) are proven up to
--
--   x ≋⟨ A ⟩ y :  equal scalars, equal entries of tensors, componentwise.
--
-- This is the logical relation of Syntax.Free.Relation for the base
-- relation ≡ on scalars and pointwise ≡ on tensors.  Every generator
-- respects it (gen-resp: the generators use their tensor arguments only
-- by reading entries), so every morphism does (⟦⟧-resp), and so does
-- equality in a quotient by a theory with sound axioms (Respects).
------------------------------------------------------------------------

open import Algebra.Bundles.Raw using (RawSemiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)

module Signature.Linalg.Pointwise {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R) where

open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Level using (lift)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Binary.PropositionalEquality.Properties using (isEquivalence)

open import Syntax.Ty
open import Linear.Index using (Prod; P; foldᴾ; foldᴾ-cong; eqᴾ; ⌜_⌝; _⇒ⁱ_)
import Linear.Index as I
open import Linear.Index.Affine using (⟦_⟧ᵃ)
open import Linear.Sum.Base using (∑-cong≡)
import Linear.Einsum.Base
open import Semantics.Reference R using (⟦_⟧ᵀ)
open import Signature.Linalg
open Reference R ops
open import Syntax.Free Linalg as F using (_⇒_)
import Syntax.Free.Relation Linalg ⟦_⟧ᵀ as Rel

private
  variable
    A B : Obj

------------------------------------------------------------------------
-- The relation: ≡ on scalars, entry by entry on tensors

Rᵗ : ∀ t → ⟦ t ⟧ᵀ → ⟦ t ⟧ᵀ → Set c
Rᵗ (scalar s)   x y = x ≡ y
Rᵗ (tensor S s) x y = ∀ p → x p ≡ y p

Rᵗ-eq : ∀ t → IsEquivalence (Rᵗ t)
Rᵗ-eq (scalar s)   = isEquivalence
Rᵗ-eq (tensor S s) = record
  { refl = λ p → refl ; sym = λ e p → sym (e p) ; trans = λ e e′ p → trans (e p) (e′ p) }

open Rel.Equality Rᵗ Rᵗ-eq public

------------------------------------------------------------------------
-- Every generator respects it

gatherAll-resp : ∀ {s Z Ss} (fs : Maps Z Ss) {xs ys : ⟦ Ins Ss s ⟧ₒ} →
                 xs ≋⟨ Ins Ss s ⟩ ys → ∀ z → gatherAll fs xs z ≡ gatherAll fs ys z
gatherAll-resp []       e         z = refl
gatherAll-resp (f ∷ fs) {_ , _} {_ , _} (e , es) z =
  cong₂ _,_ (e (⟦ f ⟧ᵃ z)) (gatherAll-resp fs es z)

combine-resp : ∀ s c {Z T} (g : Z ⇒ⁱ T) {v w : P Z → _} → (∀ z → v z ≡ w z) →
               ∀ t → combine s c g v t ≡ combine s c g w t
combine-resp s sumᶜ {Z} g e t =
  ∑-cong≡ (R s) ⌜ Z ⌝ (λ z → cong (RawSemiring._*_ (R s) _) (e z))
combine-resp s maxᶜ {Z} {T} g {v} {w} e t =
  foldᴾ-cong _ _ Z (λ z → pick (eqᴾ T t (I.⟦ g ⟧ z)) (e z))
  where
  pick : ∀ b {x y m} → x ≡ y → (if b then x else m) ≡ (if b then y else m)
  pick Data.Bool.Base.true  q = q
  pick Data.Bool.Base.false q = refl

gen-resp : ∀ (g : Linalg A B) {x y} → x ≋⟨ A ⟩ y → ⟦ g ⟧ᴳ x ≋⟨ B ⟩ ⟦ g ⟧ᴳ y
gen-resp (map s fs b)           e = λ z → cong Ar.⟦ b ⟧ (gatherAll-resp fs e z)
gen-resp (reduce s c g)         e = combine-resp s c g e
gen-resp (scatterᵃ s {Z} g)     e = λ t → ∑-cong≡ (R s) ⌜ Z ⌝ (λ z → cong (RawSemiring._*_ (R s) _) (e z))
gen-resp (mapReduce s c fs g b) e =
  combine-resp s c g (λ z → cong Ar.⟦ b ⟧ (gatherAll-resp fs e z))

-- The two-result map respects it as well.
pair-resp : ∀ (g : MapPair A B) {x y} → x ≋⟨ A ⟩ y → ⟦ g ⟧ᴾ x ≋⟨ B ⟩ ⟦ g ⟧ᴾ y
pair-resp (mapPair s fs b) e =
  (λ z → cong (λ a → proj₁ (Ar.⟦ b ⟧ a)) (gatherAll-resp fs e z))
  , (λ z → cong (λ a → proj₂ (Ar.⟦ b ⟧ a)) (gatherAll-resp fs e z))
pair-resp (mapReducePair s fs g b) e =
  combine-resp s sumᶜ g (λ z → cong (λ a → proj₁ (Ar.⟦ b ⟧ a)) (gatherAll-resp fs e z))
  , combine-resp s sumᶜ g (λ z → cong (λ a → proj₂ (Ar.⟦ b ⟧ a)) (gatherAll-resp fs e z))

------------------------------------------------------------------------
-- Hence every morphism does, and so does equality in a quotient by a
-- theory with sound axioms.

open Rel.Resp Rᵗ Rᵗ-eq ⟦_⟧ᴳ gen-resp using ()
  renaming (resp to ⟦⟧-resp; module Over to Respects) public
