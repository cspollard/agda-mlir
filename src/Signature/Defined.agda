{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Defined generators: generators that come with a specification body,
-- a program over a base signature Σ.
--
--   call name body   is emitted as  func.call @name(…), with body
--                    emitted once as  func.func @name;
--   raw mlir body    is emitted as the MLIR template (see
--                    Signature.Raw), with body as its specification.
--
-- Their meaning is inlining: the substitution functor
--
--   inline : Free (Σ ⊕ Defined Σ) → Free Σ
--
-- so every semantics of Σ extends to Σ ⊕ Defined Σ (and, by
-- Syntax.Free.Subst.⟦⟧-subst, uniquely so).  That a call computes its
-- body is the job of MLIR; that a raw template computes its body is a
-- trusted claim, checked by the random tests.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig; _⊕_)

module Signature.Defined (Σ : Sig) where

open import Data.List.Base as List using (List; []; _∷_)
open import Data.String.Base using (String; _++_; intersperse)
open import Data.String.Properties using (_==_)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
import Syntax.Free Σ as F
open import Codegen.Emit using (PrintGen; Names; names; showTy)
open import Signature.Raw using (instantiate)

data Defined (A B : Obj) : Set where
  call : String → A F.⇒ B → Defined A B
  raw  : String → A F.⇒ B → Defined A B

import Syntax.Free (Σ ⊕ Defined) as G

-- The body (specification) of a defined generator.
body : ∀ {A B} → Defined A B → A F.⇒ B
body (call _ b) = b
body (raw  _ b) = b

------------------------------------------------------------------------
-- Inlining

open import Syntax.Free.Subst (Σ ⊕ Defined) Σ public using (⟪_⟫; ⟪⟫-resp-≈; ⟪_⟫F; ⟪⟫-isCartesian)

unfoldGen : ∀ {A B} → (Σ ⊕ Defined) A B → A F.⇒ B
unfoldGen (inj₁ s) = F.gen s
unfoldGen (inj₂ d) = body d

inline : ∀ {A B} → A G.⇒ B → A F.⇒ B
inline = ⟪_⟫ unfoldGen

------------------------------------------------------------------------
-- Printing

printDefined : PrintGen Defined
printDefined {A} {B} (call name _) ins outs =
  (results ++ "func.call @" ++ name ++ "(" ++ intersperse ", " (names ins) ++ ") : ("
     ++ tys A ++ ") -> (" ++ tys B ++ ")") ∷ []
  where
    tys : Obj → String
    tys X = intersperse ", " (List.map showTy (leaves X))
    results : String
    results = binders (names outs)
      where binders : List String → String
            binders [] = ""
            binders rs = intersperse ", " rs ++ " = "
printDefined (raw mlir _) ins outs = instantiate (names ins) (names outs) mlir ∷ []

------------------------------------------------------------------------
-- The functions a program calls, to be emitted as func.func.
-- (Call names are assumed to identify bodies; duplicates are dropped.)

record Def : Set where
  constructor def
  field
    name : String
    dom  : Obj
    cod  : Obj
    prog : dom F.⇒ cod

calls : ∀ {A B} → A G.⇒ B → List Def
calls G.id                         = []
calls (f G.∘ g)                    = calls g List.++ calls f
calls (G.gen (inj₁ _))             = []
calls (G.gen {A} {B} (inj₂ (call n b))) = def n A B b ∷ []
calls (G.gen (inj₂ (raw _ _)))     = []
calls G.!                          = []
calls G.π₁                         = []
calls G.π₂                         = []
calls G.⟨ f , g ⟩                  = calls f List.++ calls g

dedup : List Def → List Def
dedup = List.deduplicateᵇ (λ d e → Def.name d == Def.name e)
