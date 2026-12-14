{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The equational theory of the linalg generators (Linalg): equations
-- between morphisms of the free cartesian category over Linalg that
-- hold in the reference semantics.
--
--   fusion   reduce c g ∘ map fs b  =  mapReduce c fs g b
--            (when the fused generic meets linalg's side condition)
--   mfusion  map (f ∷ fs) b₂ ∘ ⟨ map gs b₁ ∘ h , rest ⟩  =  the fused map
--            (when f is a projection: windows of windows are not affine)
--
-- fusion holds up to equality in the reference semantics; mfusion holds
-- only entry by entry (tensors are functions, and --safe has no function
-- extensionality), so the axioms are sound for the pointwise equality
-- of Signature.Linalg.Pointwise (Signature.Linalg.Theory.Sound).
--
-- They are the axioms of the quotient Syntax.Free.Quotient Linalg
-- LinalgTh.  A rewrite oriented along an axiom is sound in every model
-- that satisfies the axioms (Syntax.Free.Universal's Interpret.Over);
-- Linalg.Theory.Sound proves them for the reference semantics.
------------------------------------------------------------------------

module Signature.Linalg.Theory where

open import Syntax.Ty
open import Signature.Linalg
open import Signature.Arith as Arith using (S)
open import Signature.Real using (Body)
import Syntax.Free Body as A
open import Linear.Index using (_⇒ⁱ_)
open import Data.List.Base using (_∷_)
open import Data.Product.Base using (proj₁)
open import Linear.Index.Affine using (_⇒ᵃ_; Proj)
open import Signature.Linalg.MapFuse.Base
open import Syntax.Free.Core Linalg using (_⇒_; gen; _∘_)

data LinalgTh : ∀ {A B} → A ⇒ B → A ⇒ B → Set where
  fusion : ∀ s k {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ⁱ T)
             (b : Args Ss s A.⇒ S s) .{v w} →
           LinalgTh (gen (reduce s k g {v}) ∘ gen (map s fs b))
                    (gen (mapReduce s k fs g b {w}))
  mfusion : ∀ {s Z₁ Z₂ X Gs Fs} (f : Z₂ ⇒ᵃ Z₁) (pr : Proj f) (fs : Maps Z₂ Fs)
              (b₂ : Args (Z₁ ∷ Fs) s A.⇒ S s) (gs : Maps Z₁ Gs) (b₁ : Args Gs s A.⇒ S s)
              (h : X ⇒ Ins Gs s) (rest : X ⇒ Ins Fs s) →
            LinalgTh (unfused s f fs b₂ gs b₁ h rest) (fused s (proj₁ pr) fs b₂ gs b₁ h rest)
