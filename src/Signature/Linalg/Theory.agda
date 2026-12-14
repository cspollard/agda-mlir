{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The equational theory of the linalg generators (Linalg): equations
-- between morphisms of the free cartesian category over Linalg that
-- hold in the reference semantics.
--
--   fusion   reduce c g ∘ map fs b  =  mapReduce c fs g b
--            (when the fused generic meets linalg's side condition)
--
-- They are the axioms of the quotient Syntax.Free.Quotient Linalg
-- LinalgTh.  A rewrite oriented along an axiom is sound in every model
-- that satisfies the axioms (Syntax.Free.Universal's Interpret.Over);
-- Linalg.Laws proves them for the reference semantics.
------------------------------------------------------------------------

module Signature.Linalg.Theory where

open import Syntax.Ty
open import Signature.Linalg
open import Signature.Arith as Arith using (S)
open import Signature.Real using (Body)
import Syntax.Free Body as A
open import Linear.Index using (_⇒ⁱ_)
open import Syntax.Free.Core Linalg using (_⇒_; gen; _∘_)

data LinalgTh : ∀ {A B} → A ⇒ B → A ⇒ B → Set where
  fusion : ∀ s k {Z Ss T} (fs : Maps Z Ss) (g : Z ⇒ⁱ T)
             (b : Args Ss s A.⇒ S s) .{v w} →
           LinalgTh (gen (reduce s k g {v}) ∘ gen (map s fs b))
                    (gen (mapReduce s k fs g b {w}))
