{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forward-mode AD as a cartesian functor on the free cartesian
-- category (a prototype, see DesignRoadmap.md: "Spike").
--
-- The bundle of a base type t is the pair of a value and a tangent,
-- t × t.  By the universal property (Syntax.Free.Universal) with the
-- free category on the same signature as target, a derivative for each
-- generator
--
--   Dᴳ σ : Bun A ⇒ Bun B        (Bun A = ⟦ A ⟧ₒ for V t = t × t)
--
-- extends to a unique cartesian functor
--
--   D : A ⇒ B  →  Bun A ⇒ Bun B
--
-- with D (g ∘ f) = D g ∘ D f, D ⟨ f , g ⟩ = ⟨ D f , D g ⟩, D π₁ = π₁ ...
-- The chain rule is functoriality; no case of D is written by hand
-- except the generators'.  Bun is the object map, by recursion on the
-- object (Bun (A × B) = Bun A × Bun B, so there is no zip to insert).
--
-- D is syntax over the same signature, so it composes with itself
-- (second derivatives) and with any reverse derivative that is itself
-- a program (forward over reverse: Hessian-vector products), and is
-- emitted like any program.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module AD.Forward (Σ Σ′ : Sig) where

open import Syntax.Ty
import Syntax.Free.Category Σ′ as C

-- The bundle of a base type: value and tangent.
V : Ty → Obj
V t = ‵ t × ‵ t

open import Syntax.Free.Universal Σ C.FreeCC V public renaming (⟦_⟧ₒ to Bun)

-- Source Σ, target Σ′: the derivative of a generator of Σ is a term over
-- Σ′ (equal when the signature is closed under derivatives, as scalar
-- bodies are; different when a signature is not closed under derivatives).
-- Given the derivative of every generator, D.
module Derivative (Dᴳ : Gens) = Interpret Dᴳ renaming (⟦_⟧ to D)
