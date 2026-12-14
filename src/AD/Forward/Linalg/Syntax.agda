{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The syntactic part of AD.Forward.Linalg: the derivative of the
-- generators of Linalg, with no semantic
-- parameters, so that D can be emitted as code (Testing.Forward).
-- AD.Forward.Linalg proves it correct.
------------------------------------------------------------------------

module AD.Forward.Linalg.Syntax where

open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Signature.Arith using (S; isFloat)
open import Signature.Real using (Body)
open import Signature.Linalg
open import Linear.Index using (results; _⇒ⁱ_)
open import Linear.Index.Affine using (idᵃ; fromⁱ)
open import Signature.Arith using (mul)
open import Signature.Real using (ge)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Bool.Base using (true; _∧_) renaming (T to True)
open import Signature.Linalg.MapFuse.Base using (_++ᵐ_; append; L; R)
import Syntax.Free Body as B
open import Syntax.Free Linalg hiding (Δ)
import AD.Forward Body Body as BFwd
open import AD.Forward.Body.Syntax using (bodyD)

import AD.Forward Linalg Linalg as Fwd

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

-- The tangent of a body.
bodyT : ∀ s Ss → Args Ss s B.⇒ S s → Args (Ss ++ Ss) s B.⇒ S s
bodyT s Ss b = B.π₂ B.∘ (bodyD b B.∘ (zipArgs s Ss B.∘ B.⟨ L s Ss Ss , R s Ss Ss ⟩))

------------------------------------------------------------------------
-- The derivative of the generators

-- The float flag of a max mapReduce's side condition.
mrFloat : ∀ s {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ⁱ T) → True (validMapReduce s maxᶜ fs g) → True (isFloat s)
mrFloat s {Z} fs g w = ∧-fst (isFloat s) (covers {Z} (resultsAll fs ++ results g) ∧ distinct (results g)) w

-- The tangent of a max reduction at the max y: the sum over each fibre
-- of [x ≥ y] times the tangent of x (every maximiser at a tie).
maskᴮ : ∀ s {Z T} → .{fl : True (isFloat s)} → Args (Z ∷ T ∷ Z ∷ []) s B.⇒ S s
maskᴮ s {fl = fl} = B.gen (inj₁ (mul s)) B.∘ B.⟨ B.gen (inj₂ (ge s {fl})) B.∘ B.⟨ B.π₁ , B.π₁ B.∘ B.π₂ ⟩
                                          , B.π₁ B.∘ B.π₂ B.∘ B.π₂ ⟩

-- The same for the fused form: the body of a mapReduce max, its
-- tangent (both over Ss), and the max y as the last input.
maskᴮ′ : ∀ s Ss T → .{fl : True (isFloat s)} → Args Ss s B.⇒ S s → Args ((Ss ++ Ss) ++ T ∷ []) s B.⇒ S s
maskᴮ′ s Ss T {fl = fl} b =
  B.gen (inj₁ (mul s))
  B.∘ B.⟨ B.gen (inj₂ (ge s {fl})) B.∘ B.⟨ b B.∘ (L s Ss Ss B.∘ L s (Ss ++ Ss) (T ∷ []))
                                         , B.π₁ B.∘ R s (Ss ++ Ss) (T ∷ []) ⟩
        , bodyT s Ss b B.∘ L s (Ss ++ Ss) (T ∷ []) ⟩

Dᴳ : Fwd.Gens
Dᴳ (map s {Ss = Ss} fs b) =
  ⟨ gen (map s fs b) ∘ (π₁ ∘ unzipIns s Ss)
  , gen (map s (fs ++ᵐ fs) (bodyT s Ss b)) ∘ (append s Ss Ss ∘ unzipIns s Ss) ⟩
Dᴳ (reduce s sumᶜ g {w}) = ⟨ gen (reduce s sumᶜ g {w}) ∘ π₁ , gen (reduce s sumᶜ g {w}) ∘ π₂ ⟩
Dᴳ (reduce s maxᶜ {Z} {T} g {w}) =
  ⟨ gen (reduce s maxᶜ g {w}) ∘ π₁
  , gen (reduce s sumᶜ g {∧-snd (isFloat s) (distinct (results g)) w})
    ∘ (gen (map s (idᵃ Z ∷ fromⁱ g ∷ idᵃ Z ∷ []) (maskᴮ s {Z} {T} {fl = ∧-fst (isFloat s) (distinct (results g)) w}))
       ∘ ⟨ π₁ , ⟨ gen (reduce s maxᶜ g {w}) ∘ π₁ , ⟨ π₂ , ! ⟩ ⟩ ⟩) ⟩
Dᴳ (mapReduce s sumᶜ {Z} {Ss} fs g b {w}) =
  ⟨ gen (mapReduce s sumᶜ fs g b {w}) ∘ (π₁ ∘ unzipIns s Ss)
  , gen (reduce s sumᶜ g {∧-snd (covers {Z} (resultsAll fs ++ results g)) _ (∧-snd true _ w)})
    ∘ (gen (map s (fs ++ᵐ fs) (bodyT s Ss b)) ∘ (append s Ss Ss ∘ unzipIns s Ss)) ⟩
Dᴳ (mapReduce s maxᶜ {Z} {Ss} {T} fs g b {w}) =
  ⟨ Y ∘ (π₁ ∘ unzipIns s Ss)
  , gen (reduce s sumᶜ g {∧-snd (covers {Z} (resultsAll fs ++ results g)) _ (∧-snd (isFloat s) _ w)})
    ∘ (gen (map s ((fs ++ᵐ fs) ++ᵐ (fromⁱ g ∷ [])) (maskᴮ′ s Ss T {fl = mrFloat s fs g w} b))
       ∘ (append s (Ss ++ Ss) (T ∷ []) ∘ ⟨ append s Ss Ss ∘ unzipIns s Ss , ⟨ Y ∘ (π₁ ∘ unzipIns s Ss) , ! ⟩ ⟩)) ⟩
  where Y = gen (mapReduce s maxᶜ fs g b {w})
Dᴳ (scatterᵃ s g) = ⟨ gen (scatterᵃ s g) ∘ π₁ , gen (scatterᵃ s g) ∘ π₂ ⟩

------------------------------------------------------------------------
-- The functor

-- The forward derivative of a Linalg program, as a Linalg program.
D : ∀ {A B} → A ⇒ B → Fwd.Bun A ⇒ Fwd.Bun B
D = Fwd.Derivative.D Dᴳ
