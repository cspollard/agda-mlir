{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forward-mode AD of the sum-only linalg ops (a prototype of AD.Forward
-- beyond scalars): map, sum reductions, scatter.
--
-- The source signature is the fragment SumLinalg of Linalg without the
-- max reductions and the fused mapReduce (those need rules not written
-- here); the target is all of Linalg, so the derivative of a source
-- generator is a Linalg term and D sends SumLinalg programs to Linalg
-- programs by the universal property (this is why AD.Forward has a
-- source and a target signature).  The rules below use only map, sum
-- reductions and scatter, so the fragment is closed under D, but the
-- target is left as Linalg for simplicity.
--
-- On the bundle (a tensor and its tangent) the rules are:
--
--   reduce, scatterᵃ (linear)   ⟨ op x , op x′ ⟩
--   map fs b                    ⟨ map fs b xs ,
--                                 map (fs ++ fs) b′ (xs ++ xs′) ⟩
--
-- where b′ is the tangent of the scalar body, read through D of
-- AD.Forward.Body: b′ (args ++ targs) = snd (D b (zip args targs)).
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

open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)

open import Syntax.Ty
open import Syntax.Sig using (Sig)
open import Signature.Arith using (S)
open import Signature.Real using (Body)
open import Signature.Linalg
open import Signature.Linalg.MapFuse.Base using (_++ᵐ_; append; L; R)
import Syntax.Free Body as B
open import Syntax.Free Linalg hiding (Δ)
import AD.Forward Body Body as BFwd

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ)
import AD.Forward.Body Rs ops s₀ law as FB
module BR = Signature.Real.Reference Raw ops
module LR = Signature.Linalg.Reference Raw ops
open import Signature.Linalg.Pointwise Raw ops using (Rᵗ; Rᵗ-eq; gen-resp)
open import Signature.Linalg.Theory.Sound Raw ops using (gather-L; gather-R)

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
bodyT s Ss b = B.π₂ B.∘ (FB.bodyD b B.∘ (zipArgs s Ss B.∘ B.⟨ L s Ss Ss , R s Ss Ss ⟩))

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
-- Semantics and the semantic forward derivative

⟦_⟧ˢᴳ : ∀ {A B} → SumLinalg A B → LR.⟦ A ⟧ₒ → LR.⟦ B ⟧ₒ
⟦ g , _ ⟧ˢᴳ = LR.⟦ g ⟧ᴳ

Tᴳ : ∀ {A B} → SumLinalg A B → LR.⟦ A ⟧ₒ → LR.⟦ A ⟧ₒ → LR.⟦ B ⟧ₒ
Tᴳ (map s fs b , _)           xs vs z = FB.T b (LR.gatherAll fs xs z) (LR.gatherAll fs vs z)
Tᴳ (reduce s c g , _)         _  v    = LR.combine s c g v
Tᴳ (mapReduce _ _ _ _ _ , ())
Tᴳ (scatterᵃ s g , _)         _  v    = LR.⟦ scatterᵃ s g ⟧ᴳ v

import AD.Forward.CorrectRel {SumLinalg} {Linalg} ⟦_⟧ᵀ Rᵗ Rᵗ-eq as FR
open FR.Model ⟦_⟧ˢᴳ LR.⟦_⟧ᴳ gen-resp Tᴳ Dᴳ using (zip; T)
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

-- The tangent body at doubled inputs is the tangent of the body at their halves.
bodyT-ok : ∀ s Ss (b : Args Ss s B.⇒ S s) g →
           BR.⟦ bodyT s Ss b ⟧ g ≡ FB.T b (BR.⟦ L s Ss Ss ⟧ g) (BR.⟦ R s Ss Ss ⟧ g)
bodyT-ok s Ss b g =
  cong proj₂ (trans (cong (BR.⟦_⟧ (FB.bodyD b)) (zipArgs-ok s Ss (BR.⟦ L s Ss Ss ⟧ g) (BR.⟦ R s Ss Ss ⟧ g)))
                    (FB.D-correct b (BR.⟦ L s Ss Ss ⟧ g) (BR.⟦ R s Ss Ss ⟧ g)))

Dᴳ-ok : ∀ {A B} (σ : SumLinalg A B) x v →
        Eqˡ (Fwd.Bun B) (⟦ Dᴳ σ ⟧ˡ (zip A x v)) (zip B (⟦ σ ⟧ˢᴳ x) (Tᴳ σ x v))
Dᴳ-ok (map s {Ss = Ss} fs b , _) xs vs =
  (λ z → cong (λ w → LR.⟦ map s fs b ⟧ᴳ (proj₁ w) z) (unzip-ok s Ss xs vs))
  , (λ z → trans (cong (λ w → LR.⟦ map s (fs ++ᵐ fs) (bodyT s Ss b) ⟧ᴳ (⟦ append s Ss Ss ⟧ˡ w) z)
                       (unzip-ok s Ss xs vs))
                 (trans (bodyT-ok s Ss b (LR.gatherAll (fs ++ᵐ fs) (⟦ append s Ss Ss ⟧ˡ (xs , vs)) z))
                        (cong₂ (FB.T b) (gather-L fs fs xs vs z) (gather-R fs fs xs vs z))))
Dᴳ-ok (reduce s .sumᶜ g {w} , refl) x v = (λ p → refl) , (λ p → refl)
Dᴳ-ok (mapReduce _ _ _ _ _ , ())    x v
Dᴳ-ok (scatterᵃ s g , _)            x v = (λ p → refl) , (λ p → refl)

-- Hence D computes the forward derivative of every sum-only program.
open FR.Model ⟦_⟧ˢᴳ LR.⟦_⟧ᴳ gen-resp Tᴳ Dᴳ using (module Proof)
open Proof Dᴳ-ok public using (D-correct)
