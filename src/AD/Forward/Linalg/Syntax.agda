{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The syntactic part of AD.Forward.Linalg: the sum-only fragment of
-- Linalg and the derivative of its generators, with no semantic
-- parameters, so that D can be emitted as code (Testing.Forward).
-- AD.Forward.Linalg proves it correct.
------------------------------------------------------------------------

module AD.Forward.Linalg.Syntax where

open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Signature.Arith using (S)
open import Signature.Real using (Body)
open import Signature.Linalg
open import Signature.Linalg.MapFuse.Base using (_++ᵐ_; append; L; R)
import Syntax.Free Body as B
open import Syntax.Free Linalg hiding (Δ)
import AD.Forward Body Body as BFwd
open import AD.Forward.Body.Syntax using (bodyD)

------------------------------------------------------------------------
-- The fragment

SumOnly : ∀ {A B} → Linalg A B → Set
SumOnly (map _ _ _)         = ⊤
SumOnly (reduce _ c _)      = c ≡ sumᶜ
SumOnly (mapReduce _ _ _ _ _) = ⊥
SumOnly (scatterᵃ _ _)      = ⊤

SumLinalg : Sig
SumLinalg A B = Σ[ g ∈ Linalg A B ] SumOnly g

import AD.Forward SumLinalg Linalg as Fwd
import Syntax.Free SumLinalg as S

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

Dᴳ : Fwd.Gens
Dᴳ (map s {Ss = Ss} fs b , _) =
  ⟨ gen (map s fs b) ∘ (π₁ ∘ unzipIns s Ss)
  , gen (map s (fs ++ᵐ fs) (bodyT s Ss b)) ∘ (append s Ss Ss ∘ unzipIns s Ss) ⟩
Dᴳ (reduce s .sumᶜ g {w} , refl) = ⟨ gen (reduce s sumᶜ g {w}) ∘ π₁ , gen (reduce s sumᶜ g {w}) ∘ π₂ ⟩
Dᴳ (mapReduce _ _ _ _ _ , ())
Dᴳ (scatterᵃ s g , _) = ⟨ gen (scatterᵃ s g) ∘ π₁ , gen (scatterᵃ s g) ∘ π₂ ⟩

------------------------------------------------------------------------
-- The functor

-- The forward derivative of a sum-only program, as a Linalg program.
D : ∀ {A B} → A S.⇒ B → Fwd.Bun A ⇒ Fwd.Bun B
D = Fwd.Derivative.D Dᴳ
