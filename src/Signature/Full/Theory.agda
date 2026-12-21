{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The equational theory of tensor programs over the full signature
-- (Signature.Full), and its two fusion passes: the axioms of
-- Signature.Linalg.Theory, stated at the linalg generators of Σ, so that
-- the producer's inputs may be any program over Σ.
--
--   fuse, mfuse       the passes (Syntax.Free.Rewrite, one rule each)
--   fuse-≈, mfuse-≈   each equals its input in the quotient by FullTh
--   fuseˢ             both rules, seeing through shared values
--                     (Syntax.Free.Share), for generated code
--
-- That the axioms hold for values and derivatives, and hence that the
-- passes keep the gradient, is AD.Full.Theory.
------------------------------------------------------------------------

module Signature.Full.Theory where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Bool.Properties using () renaming (T? to True?)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing; _<∣>_) renaming (map to mapᴹ)
open import Data.Product.Base using (∃; _,_; proj₁)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import Syntax.Ty
open import Signature.Arith using (S)
open import Signature.Real using (Body)
open import Signature.Linalg
open import Signature.Linalg.MapFuse.Base using (_++ᵐ_; precomp; L; R)
open import Signature.Full using (Σ; eqΣ)
open import Linear.Index using (_⇒ⁱ_)
open import Linear.Index.Affine using (_⇒ᵃ_; Proj; proj?)
import Syntax.Free Body as B
open import Syntax.Free Σ hiding (Δ)
import Syntax.Free.Quotient
import Syntax.Free.Rewrite
import Syntax.Free.Share

private
  variable
    A C X : Obj

-- A linalg generator, in Σ.
pattern lin g = inj₂ (inj₁ g)

-- Concatenate input tuples (as Signature.Linalg.MapFuse.Base's append).
appendᶠ : ∀ s Gs Fs → Ins Gs s × Ins Fs s ⇒ Ins (Gs ++ Fs) s
appendᶠ s []       Fs = π₂
appendᶠ s (G ∷ Gs) Fs = ⟨ π₁ ∘ π₁ , appendᶠ s Gs Fs ∘ ⟨ π₂ ∘ π₁ , π₂ ⟩ ⟩

unfusedᶠ : ∀ {Z₁ Z₂ Gs Fs} s (f : Z₂ ⇒ᵃ Z₁) (fs : Maps Z₂ Fs) (b₂ : Args (Z₁ ∷ Fs) s B.⇒ S s)
             (gs : Maps Z₁ Gs) (b₁ : Args Gs s B.⇒ S s) (h : X ⇒ Ins Gs s) (rest : X ⇒ Ins Fs s) →
           X ⇒ Tsr Z₂ s
unfusedᶠ s f fs b₂ gs b₁ h rest =
  gen (lin (map s (f ∷ fs) b₂)) ∘ ⟨ gen (lin (map s gs b₁)) ∘ h , rest ⟩

fusedᶠ : ∀ {Z₁ Z₂ Gs Fs} s (p : Z₂ ⇒ⁱ Z₁) (fs : Maps Z₂ Fs) (b₂ : Args (Z₁ ∷ Fs) s B.⇒ S s)
           (gs : Maps Z₁ Gs) (b₁ : Args Gs s B.⇒ S s) (h : X ⇒ Ins Gs s) (rest : X ⇒ Ins Fs s) →
         X ⇒ Tsr Z₂ s
fusedᶠ {Gs = Gs} {Fs} s p fs b₂ gs b₁ h rest =
  gen (lin (map s (precomp gs p ++ᵐ fs) (b₂ B.∘ B.⟨ b₁ B.∘ L s Gs Fs , R s Gs Fs ⟩)))
  ∘ (appendᶠ s Gs Fs ∘ ⟨ h , rest ⟩)

data FullTh : ∀ {A C} → A ⇒ C → A ⇒ C → Set where
  fusion : ∀ s k {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ⁱ T)
             (b : Args Ss s B.⇒ S s) .{v w} →
           FullTh (gen (lin (reduce s k g {v})) ∘ gen (lin (map s fs b)))
                  (gen (lin (mapReduce s k fs g b {w})))
  mfusion : ∀ {s Z₁ Z₂ X Gs Fs} (f : Z₂ ⇒ᵃ Z₁) (pr : Proj f) (fs : Maps Z₂ Fs)
              (b₂ : Args (Z₁ ∷ Fs) s B.⇒ S s) (gs : Maps Z₁ Gs) (b₁ : Args Gs s B.⇒ S s)
              (h : X ⇒ Ins Gs s) (rest : X ⇒ Ins Fs s) →
            FullTh (unfusedᶠ s f fs b₂ gs b₁ h rest) (fusedᶠ s (proj₁ pr) fs b₂ gs b₁ h rest)

------------------------------------------------------------------------
-- The passes

open Syntax.Free.Rewrite Σ FullTh

fusionRule : Rule
fusionRule (gen (lin (reduce s c g {v}))) (gen (lin (map _ fs b))) = valid (True? (validMapReduce s c fs g))
  where
  valid : Dec (True (validMapReduce s c fs g)) →
          Maybe (∃ (FullTh (gen (lin (reduce s c g {v})) ∘ gen (lin (map s fs b)))))
  valid (yes p) = just (_ , fusion s c fs g b {v} {p})
  valid (no _)  = nothing
fusionRule _ _ = nothing

mfusionRule : Rule
mfusionRule (gen (lin (map s (f ∷ fs) b₂))) ⟨ gen (lin (map _ gs b₁)) ∘ h , rest ⟩ =
  mapᴹ (λ p → _ , mfusion f p fs b₂ gs b₁ h rest) (proj? f)
mfusionRule _ _ = nothing

fuse mfuse : A ⇒ C → A ⇒ C
fuse  = pass fusionRule
mfuse = pass mfusionRule

module Q = Syntax.Free.Quotient Σ FullTh

fuse-≈ : ∀ (f : A ⇒ C) → fuse f Q.≈ f
fuse-≈ = pass-≈ fusionRule

mfuse-≈ : ∀ (f : A ⇒ C) → mfuse f Q.≈ f
mfuse-≈ = pass-≈ mfusionRule

open Syntax.Free.Share Σ FullTh eqΣ using (share; share-≈)

bothRules : Rule
bothRules f g = mfusionRule f g <∣> fusionRule f g

-- the fuel bounds the length of a chain rewritten at one binding
fuseˢ : A ⇒ C → A ⇒ C
fuseˢ = share bothRules 8

fuseˢ-≈ : ∀ (f : A ⇒ C) → fuseˢ f Q.≈ f
fuseˢ-≈ = share-≈ bothRules 8
