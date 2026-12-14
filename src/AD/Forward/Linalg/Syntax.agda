{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The syntactic part of AD.Forward.Linalg: the derivative of the
-- generators of Linalg, as programs over Linalg ⊕ MapPair, with no
-- semantic parameters, so that D can be emitted as code
-- (Testing.Forward).  AD.Forward.Linalg proves it correct.
--
-- MapPair (Signature.Linalg) is the map with two results.  The bundle of
-- a tensor and its tangent is a pair of tensors, so the derivative of
-- map is one MapPair whose body is the bundle form of the scalar body
-- (AD.Forward.Body: both components from one evaluation, the primal
-- shared with the tangent); the reductions are applied to its two
-- results.
------------------------------------------------------------------------

module AD.Forward.Linalg.Syntax where

open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Syntax.Ty
open import Signature.Arith using (S; isFloat)
open import Signature.Real using (Body)
open import Signature.Linalg
open import Linear.Index using (results; _⇒ⁱ_)
open import Linear.Index.Affine using (idᵃ; fromⁱ)
open import Signature.Arith using (mul)
open import Signature.Real using (ge)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Bool.Base using (true; _∧_) renaming (T to True)
open import Signature.Linalg.MapFuse.Base using (_++ᵐ_; L; R)
open import Syntax.Sig using (Sig; _⊕_)
import Syntax.Free Body as B

-- The target signature.
Σ′ : Sig
Σ′ = Linalg ⊕ MapPair

open import Syntax.Free Σ′ hiding (Δ)
import AD.Forward Body Body as BFwd
open import AD.Forward.Body.Syntax using (bodyD)

import AD.Forward Linalg Σ′ as Fwd
import Syntax.Free Linalg as F

ι₁ : ∀ {A B} → Linalg A B → A ⇒ B
ι₁ g = gen (inj₁ g)

ι₂ : ∀ {A B} → MapPair A B → A ⇒ B
ι₂ g = gen (inj₂ g)

-- A conjunction of side conditions gives its conjuncts.  (Used only
-- in the irrelevant side-condition arguments of generators.)
∧-fst : ∀ a b → True (a ∧ b) → True a
∧-fst true  b _ = tt

∧-snd : ∀ a b → True (a ∧ b) → True b
∧-snd true  b t = t

------------------------------------------------------------------------
-- Argument shuffles

-- Pair the values and the tangents of a body's arguments.
zipArgs : ∀ s Ss → Args Ss s × Args Ss s B.⇒ BFwd.Bun (Args Ss s)
zipArgs s []       = B.!
zipArgs s (_ ∷ Ss) = B.⟨ B.⟨ B.π₁ B.∘ B.π₁ , B.π₁ B.∘ B.π₂ ⟩
                       , zipArgs s Ss B.∘ B.⟨ B.π₂ B.∘ B.π₁ , B.π₂ B.∘ B.π₂ ⟩ ⟩

-- Separate the tensors and the tangents of a bundle.
unzipIns : ∀ s Ss → Fwd.Bun (Ins Ss s) ⇒ Ins Ss s × Ins Ss s
unzipIns s []       = ⟨ ! , ! ⟩
unzipIns s (_ ∷ Ss) = ⟨ ⟨ π₁ ∘ π₁ , π₁ ∘ u ⟩ , ⟨ π₂ ∘ π₁ , π₂ ∘ u ⟩ ⟩
  where u = unzipIns s Ss ∘ π₂

-- Concatenate input tuples (append of Signature.Linalg.MapFuse.Base,
-- over the target signature).
appendΣ : ∀ s Gs Fs → Ins Gs s × Ins Fs s ⇒ Ins (Gs ++ Fs) s
appendΣ s []       Fs = π₂
appendΣ s (G ∷ Gs) Fs = ⟨ π₁ ∘ π₁ , appendΣ s Gs Fs ∘ ⟨ π₂ ∘ π₁ , π₂ ⟩ ⟩

-- The bundle form of a body, at the doubled arguments (values then
-- tangents): its value and its tangent.
bodyDD : ∀ s Ss → Args Ss s B.⇒ S s → Args (Ss ++ Ss) s B.⇒ S s × S s
bodyDD s Ss b = bodyD b B.∘ (zipArgs s Ss B.∘ B.⟨ L s Ss Ss , R s Ss Ss ⟩)

------------------------------------------------------------------------
-- The derivative of the generators

-- The side condition of the reduction inside a mapReduce.
mrSum : ∀ s {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ⁱ T) → True (validMapReduce s sumᶜ fs g) → True (validReduce s sumᶜ g)
mrSum s {Z} fs g w = ∧-snd (covers {Z} (resultsAll fs ++ results g)) (distinct (results g)) (∧-snd true _ w)

mrMax : ∀ s {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ⁱ T) → True (validMapReduce s maxᶜ fs g) → True (validReduce s maxᶜ g)
mrMax s {Z} fs g w =
  both (∧-fst (isFloat s) _ w) (∧-snd (covers {Z} (resultsAll fs ++ results g)) (distinct (results g)) (∧-snd (isFloat s) _ w))

-- The float flag of a max mapReduce's side condition.
mrFloat : ∀ s {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ⁱ T) → True (validMapReduce s maxᶜ fs g) → True (isFloat s)
mrFloat s {Z} fs g w = ∧-fst (isFloat s) (covers {Z} (resultsAll fs ++ results g) ∧ distinct (results g)) w

-- The tangent of a max reduction at the max y: the sum over each fibre
-- of [x ≥ y] times the tangent of x (every maximiser at a tie).
maskᴮ : ∀ s {Z T} → .{fl : True (isFloat s)} → Args (Z ∷ T ∷ Z ∷ []) s B.⇒ S s
maskᴮ s {fl = fl} = B.gen (inj₁ (mul s)) B.∘ B.⟨ B.gen (inj₂ (ge s {fl})) B.∘ B.⟨ B.π₁ , B.π₁ B.∘ B.π₂ ⟩
                                          , B.π₁ B.∘ B.π₂ B.∘ B.π₂ ⟩

-- The derivative of a sum reduction (linear), and of a max reduction.
sumTangent : ∀ s {Z T} (g : Z ⇒ⁱ T) → .{w : True (validReduce s sumᶜ g)} → Fwd.Bun (Tsr Z s) ⇒ Fwd.Bun (Tsr T s)
sumTangent s g {w} = ⟨ ι₁ (reduce s sumᶜ g {w}) ∘ π₁ , ι₁ (reduce s sumᶜ g {w}) ∘ π₂ ⟩

maxTangent : ∀ s {Z T} (g : Z ⇒ⁱ T) → .{w : True (validReduce s maxᶜ g)} → Fwd.Bun (Tsr Z s) ⇒ Fwd.Bun (Tsr T s)
maxTangent s {Z} {T} g {w} =
  ⟨ ι₁ (reduce s maxᶜ g {w}) ∘ π₁
  , ι₁ (reduce s sumᶜ g {∧-snd (isFloat s) (distinct (results g)) w})
    ∘ (ι₁ (map s (idᵃ Z ∷ fromⁱ g ∷ idᵃ Z ∷ []) (maskᴮ s {Z} {T} {fl = ∧-fst (isFloat s) (distinct (results g)) w}))
       ∘ ⟨ π₁ , ⟨ ι₁ (reduce s maxᶜ g {w}) ∘ π₁ , ⟨ π₂ , ! ⟩ ⟩ ⟩) ⟩

-- The derivative of a map: one two-result map over the doubled inputs.
pairD : ∀ s {Z Ss} (fs : Maps Z Ss) (b : Args Ss s B.⇒ S s) → Fwd.Bun (Ins Ss s) ⇒ Fwd.Bun (Tsr Z s)
pairD s {Ss = Ss} fs b = ι₂ (mapPair s (fs ++ᵐ fs) (bodyDD s Ss b)) ∘ (appendΣ s Ss Ss ∘ unzipIns s Ss)

Dᴳ : Fwd.Gens
Dᴳ (map s fs b) = pairD s fs b
Dᴳ (reduce s sumᶜ g {w}) = sumTangent s g {w}
Dᴳ (reduce s maxᶜ g {w}) = maxTangent s g {w}
Dᴳ (mapReduce s sumᶜ fs g b {w}) = sumTangent s g {mrSum s fs g w} ∘ pairD s fs b
Dᴳ (mapReduce s maxᶜ fs g b {w}) = maxTangent s g {mrMax s fs g w} ∘ pairD s fs b
Dᴳ (scatterᵃ s g) = ⟨ ι₁ (scatterᵃ s g) ∘ π₁ , ι₁ (scatterᵃ s g) ∘ π₂ ⟩

------------------------------------------------------------------------
-- The functor

-- The forward derivative of a Linalg program, as a Linalg ⊕ MapPair program.
D : ∀ {A B} → A F.⇒ B → Fwd.Bun A ⇒ Fwd.Bun B
D = Fwd.Derivative.D Dᴳ
