{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forward-mode AD of the linalg ops (a prototype of AD.Forward beyond
-- scalars): map, sum and max reductions, mapReduce, scatter.
--
-- The source is Linalg and the target Linalg ⊕ MapPair (AD.Forward takes
-- the two signatures; MapPair, in Signature.Linalg, is the map with two
-- results).  On the bundle (a tensor and its tangent, a pair of tensors)
-- the rules are:
--
--   reduce sum, scatterᵃ (linear)   ⟨ op x , op x′ ⟩
--   map fs b                        mapPair (fs ++ fs) (D b) (xs ++ xs′)
--                                   (one pass; both results from one
--                                   evaluation of the bundle body D b)
--   mapReduce sum fs g b            the reduction's rule after the map's
--   reduce max g x                  ⟨ y , reduce sum g (map [x, y∘g, x′]
--                                         (x, y, x′) ↦ [x ≥ y]·x′) ⟩,  y = reduce max g x
--   mapReduce max fs g b            the reduce-max rule after the map's
--
-- where D b is the forward derivative of the scalar body
-- (AD.Forward.Body).  The mapReduce rules are the composite of the two
-- (so they need only the side condition of the reduction, a part of the
-- mapReduce's), and their correctness is that of the two by `resp`.
-- A max reduction sends the tangent to every maximiser ([x ≥ y] is 1 at a
-- tie), the same convention as AD.Full.Correct.  The mapReduce rules use
-- the unfused reduce ∘ map for the tangent, which needs only the side
-- condition of the reduction (distinct results), a part of the original's.
-- The correctness (D-correct, AD.Forward.CorrectRel) is up to entry-by-
-- entry equality, and its cases for a generator are the gather lemmas of
-- Signature.Linalg.Theory.Sound and D-correct of the scalar body.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Forward.Linalg {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)

import Linear.Index as I
open import Linear.Index using (P)
open import Linear.Index.Affine using (idᵃ; ⟦_⟧ᵃ; ⟦⟧-fromⁱ; fromⁱ)
open import Level using (lift)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using () renaming (T to True)
open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Signature.Arith using (S; isFloat)
open import Signature.Real using (Body)
open import Signature.Linalg
open import Signature.Linalg.MapFuse.Base using (_++ᵐ_; append; L; R)
import Syntax.Free Body as B
open import Syntax.Free Linalg hiding (Δ)
import AD.Forward Body Body as BFwd

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; Car; RefCC)
import AD.Forward.Body Rs ops s₀ law as FB
module BR = Signature.Real.Reference Raw ops
module LR = Signature.Linalg.Reference Raw ops
open import Signature.Linalg.Pointwise Raw ops using (Rᵗ; Rᵗ-eq; gen-resp; pair-resp; combine-resp; Eq)

open import AD.Forward.Linalg.Syntax public
open import Data.Sum.Base using (inj₁; inj₂)
open import Syntax.Free.Universal Σ′ RefCC ⟦_⟧ᵀ using () renaming (Gens to Gens′)
import AD.Forward Linalg Σ′ as Fwd

------------------------------------------------------------------------
-- Semantics and the semantic forward derivative

module Sm s = Semiring (Rs s)
module O = RealOps ops

Tᴳ : ∀ {A B} → Linalg A B → LR.⟦ A ⟧ₒ → LR.⟦ A ⟧ₒ → LR.⟦ B ⟧ₒ
Tᴳ (map s fs b)                  xs vs z = FB.T b (LR.gatherAll fs xs z) (LR.gatherAll fs vs z)
Tᴳ (reduce s sumᶜ g)             _  v    = LR.combine s sumᶜ g v
Tᴳ (reduce s maxᶜ g {w})         x  v    =
  LR.combine s sumᶜ g (λ z → Sm._*_ s (O._≥ᶜ_ s (x z) (LR.⟦ reduce s maxᶜ g {w} ⟧ᴳ x (I.⟦ g ⟧ z))) (v z))
Tᴳ (mapReduce s sumᶜ fs g b)     xs vs   =
  LR.combine s sumᶜ g (λ z → FB.T b (LR.gatherAll fs xs z) (LR.gatherAll fs vs z))
Tᴳ (mapReduce s maxᶜ fs g b {w}) xs vs   =
  LR.combine s sumᶜ g (λ z → Sm._*_ s (O._≥ᶜ_ s (BR.⟦ b ⟧ (LR.gatherAll fs xs z))
                                                (LR.⟦ mapReduce s maxᶜ fs g b {w} ⟧ᴳ xs (I.⟦ g ⟧ z)))
                                      (FB.T b (LR.gatherAll fs xs z) (LR.gatherAll fs vs z)))
Tᴳ (scatterᵃ s g)                _  v    = LR.⟦ scatterᵃ s g ⟧ᴳ v

import AD.Forward.CorrectRel {Linalg} {Σ′} ⟦_⟧ᵀ Rᵗ Rᵗ-eq as FR
import Syntax.Free.Relation Σ′ ⟦_⟧ᵀ as Rel′
open Rel′.Equality Rᵗ Rᵗ-eq using () renaming (Eq to Eq′)

-- The target's generators: those of Linalg, and the two-result map.
⟦_⟧ᵖ : Gens′
⟦ inj₁ g ⟧ᵖ = LR.⟦ g ⟧ᴳ
⟦ inj₂ g ⟧ᵖ = LR.⟦ g ⟧ᴾ

-- Eq does not depend on the signature, but only by its recursion on the
-- object: move between the two.
to′ : ∀ A {x y} → Eq A x y → Eq′ A x y
to′ 𝟙       e = e
to′ (‵ t)   e = e
to′ (A × B) {_ , _} {_ , _} (e₁ , e₂) = to′ A e₁ , to′ B e₂

from′ : ∀ A {x y} → Eq′ A x y → Eq A x y
from′ 𝟙       e = e
from′ (‵ t)   e = e
from′ (A × B) {_ , _} {_ , _} (e₁ , e₂) = from′ A e₁ , from′ B e₂

resp-ᵖ : ∀ {A B} (g : Σ′ A B) {x y} → Eq′ A x y → Eq′ B (⟦ g ⟧ᵖ x) (⟦ g ⟧ᵖ y)
resp-ᵖ {A} {B} (inj₁ g) e = to′ B (gen-resp g (from′ A e))
resp-ᵖ {A} {B} (inj₂ g) e = to′ B (pair-resp g (from′ A e))

open FR.Model LR.⟦_⟧ᴳ ⟦_⟧ᵖ resp-ᵖ Tᴳ Dᴳ using (zip; T; resp; ≋-refl; ≋-trans)
  renaming (⟦_⟧′ to ⟦_⟧ˡ; Eq to Eqˡ)

------------------------------------------------------------------------
-- Generators

unzip-ok : ∀ s Ss xs vs → ⟦ unzipIns s Ss ⟧ˡ (zip (Ins Ss s) xs vs) ≡ (xs , vs)
unzip-ok s []       xs vs = refl
unzip-ok s (_ ∷ Ss) xs vs =
  cong (λ u → (proj₁ xs , proj₁ u) , (proj₁ vs , proj₂ u)) (unzip-ok s Ss (proj₂ xs) (proj₂ vs))

zipArgs-ok : ∀ s Ss a b → BR.⟦ zipArgs s Ss ⟧ (a , b) ≡ FB.zip (Args Ss s) a b
zipArgs-ok s []       a        b        = refl
zipArgs-ok s (_ ∷ Ss) (x , a) (y , b) = cong ((x , y) ,_) (zipArgs-ok s Ss a b)

-- The gathers of the doubled inputs (Signature.Linalg.Theory.Sound,
-- for appendΣ in the target's semantics).
gather-L′ : ∀ {s Z Gs Fs} (gs : Maps Z Gs) (fs : Maps Z Fs) (a : LR.⟦ Ins Gs s ⟧ₒ) (b : LR.⟦ Ins Fs s ⟧ₒ) z →
            BR.⟦ L s Gs Fs ⟧ (LR.gatherAll (gs ++ᵐ fs) (⟦ appendΣ s Gs Fs ⟧ˡ (a , b)) z) ≡ LR.gatherAll gs a z
gather-L′ []       fs _       b z = refl
gather-L′ (g ∷ gs) fs (x , a) b z = cong (x (⟦ g ⟧ᵃ z) ,_) (gather-L′ gs fs a b z)

gather-R′ : ∀ {s Z Gs Fs} (gs : Maps Z Gs) (fs : Maps Z Fs) (a : LR.⟦ Ins Gs s ⟧ₒ) (b : LR.⟦ Ins Fs s ⟧ₒ) z →
            BR.⟦ R s Gs Fs ⟧ (LR.gatherAll (gs ++ᵐ fs) (⟦ appendΣ s Gs Fs ⟧ˡ (a , b)) z) ≡ LR.gatherAll fs b z
gather-R′ []       fs _       b z = refl
gather-R′ (g ∷ gs) fs (x , a) b z = gather-R′ gs fs a b z

-- The bundle body at the doubled arguments is the pair of the body and
-- its tangent, at the halves.
bodyDD-ok : ∀ s Ss (b : Args Ss s B.⇒ S s) g →
            BR.⟦ bodyDD s Ss b ⟧ g ≡ (BR.⟦ b ⟧ (BR.⟦ L s Ss Ss ⟧ g) , FB.T b (BR.⟦ L s Ss Ss ⟧ g) (BR.⟦ R s Ss Ss ⟧ g))
bodyDD-ok s Ss b g =
  trans (cong (BR.⟦_⟧ (FB.bodyD b)) (zipArgs-ok s Ss (BR.⟦ L s Ss Ss ⟧ g) (BR.⟦ R s Ss Ss ⟧ g)))
        (FB.D-correct b (BR.⟦ L s Ss Ss ⟧ g) (BR.⟦ R s Ss Ss ⟧ g))

-- D of a map: the two components of the pair map are the map and its
-- tangent.
pairD-ok : ∀ s {Z Ss} (fs : Maps Z Ss) (b : Args Ss s B.⇒ S s) xs vs →
           Eqˡ (Fwd.Bun (Tsr Z s)) (⟦ pairD s fs b ⟧ˡ (zip (Ins Ss s) xs vs))
               (zip (Tsr Z s) (LR.⟦ map s fs b ⟧ᴳ xs) (Tᴳ (map s fs b) xs vs))
pairD-ok s {Ss = Ss} fs b xs vs =
  (λ z → cong (λ w → proj₁ (BR.⟦ bodyDD s Ss b ⟧ (LR.gatherAll (fs ++ᵐ fs) (⟦ appendΣ s Ss Ss ⟧ˡ w) z)))
              (unzip-ok s Ss xs vs)
         ∙ cong proj₁ (step z))
  , (λ z → cong (λ w → proj₂ (BR.⟦ bodyDD s Ss b ⟧ (LR.gatherAll (fs ++ᵐ fs) (⟦ appendΣ s Ss Ss ⟧ˡ w) z)))
                (unzip-ok s Ss xs vs)
           ∙ cong proj₂ (step z))
  where
  _∙_ = trans
  step : ∀ z → BR.⟦ bodyDD s Ss b ⟧ (LR.gatherAll (fs ++ᵐ fs) (⟦ appendΣ s Ss Ss ⟧ˡ (xs , vs)) z)
               ≡ (BR.⟦ b ⟧ (LR.gatherAll fs xs z) , FB.T b (LR.gatherAll fs xs z) (LR.gatherAll fs vs z))
  step z = trans (bodyDD-ok s Ss b _)
                 (cong₂ _,_ (cong BR.⟦ b ⟧ (gather-L′ fs fs xs vs z))
                            (cong₂ (FB.T b) (gather-L′ fs fs xs vs z) (gather-R′ fs fs xs vs z)))

idᵃ-sem : ∀ Z (z : P Z) → ⟦ idᵃ Z ⟧ᵃ z ≡ z
idᵃ-sem Z z = trans (⟦⟧-fromⁱ (I.idⁱ Z) z) (I.⟦⟧-id Z z)

-- The three inputs of a max reduction's tangent map, at one point.
gather3 : ∀ s {Z T} (g : Z I.⇒ⁱ T) x y v z →
          LR.gatherAll {s} (idᵃ Z ∷ fromⁱ g ∷ idᵃ Z ∷ []) (x , y , v , lift tt) z
          ≡ (x z , y (I.⟦ g ⟧ z) , v z , lift tt)
gather3 s {Z} g x y v z =
  cong₂ _,_ (cong x (idᵃ-sem Z z)) (cong₂ _,_ (cong y (⟦⟧-fromⁱ g z)) (cong₂ _,_ (cong v (idᵃ-sem Z z)) refl))

-- D of a max reduction, at a bundle (x, v).
maxTangent-ok : ∀ s {Z T} (g : Z I.⇒ⁱ T) .{w : True (validReduce s maxᶜ g)} (x v : P Z → Car s) →
                Eqˡ (Fwd.Bun (Tsr T s)) (⟦ maxTangent s g {w} ⟧ˡ (x , v))
                    (LR.⟦ reduce s maxᶜ g {w} ⟧ᴳ x
                     , LR.combine s sumᶜ g (λ z → Sm._*_ s (O._≥ᶜ_ s (x z) (LR.⟦ reduce s maxᶜ g {w} ⟧ᴳ x (I.⟦ g ⟧ z))) (v z)))
maxTangent-ok s {Z} {T} g {w} x v =
  (λ p → refl)
  , combine-resp s sumᶜ g (λ z → cong BR.⟦ maskᴮ s {Z} {T} {fl = ∧-fst (isFloat s) (distinct (I.results g)) w} ⟧
                                      (gather3 s g x (LR.⟦ reduce s maxᶜ g {w} ⟧ᴳ x) v z))

Dᴳ-ok : ∀ {A B} (σ : Linalg A B) x v →
        Eqˡ (Fwd.Bun B) (⟦ Dᴳ σ ⟧ˡ (zip A x v)) (zip B (LR.⟦ σ ⟧ᴳ x) (Tᴳ σ x v))
Dᴳ-ok (map s fs b)                xs vs = pairD-ok s fs b xs vs
Dᴳ-ok (reduce s sumᶜ g)           x v   = (λ p → refl) , (λ p → refl)
Dᴳ-ok (reduce s maxᶜ g {w})       x v   = maxTangent-ok s g {w} x v
Dᴳ-ok (mapReduce s sumᶜ fs g b {w}) xs vs = resp (sumTangent s g {mrSum s fs g w}) (pairD-ok s fs b xs vs)
Dᴳ-ok (mapReduce s maxᶜ fs g b {w}) xs vs =
  ≋-trans (Fwd.Bun (Tsr _ s)) (resp (maxTangent s g {mrMax s fs g w}) (pairD-ok s fs b xs vs))
          (maxTangent-ok s g {mrMax s fs g w} (LR.⟦ map s fs b ⟧ᴳ xs) (Tᴳ (map s fs b) xs vs))
Dᴳ-ok (scatterᵃ s g)              x v   = (λ p → refl) , (λ p → refl)

-- Hence D computes the forward derivative of every Linalg program.
open FR.Model LR.⟦_⟧ᴳ ⟦_⟧ᵖ resp-ᵖ Tᴳ Dᴳ using (module Proof)
open Proof Dᴳ-ok public using (D-correct)
