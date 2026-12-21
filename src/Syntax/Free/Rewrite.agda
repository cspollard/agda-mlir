{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A rewrite engine for the free cartesian category over Σ, quotiented
-- by a theory Th.
--
-- A rule looks at a composite f ∘ g and may return an h together with
-- an axiom of Th equating f ∘ g with h: an axiom oriented left to
-- right.  The return type is the whole correctness condition, so a
-- rule carries no proof of its own, and its matching is ordinary
-- pattern matching with a catch-all.
--
--   pass r f   : rewrite f bottom up with r
--   pass-≈ r f : pass r f ≈ f in the quotient, for every rule r
--
-- A composite is matched modulo associativity on the right: when r does
-- not apply to f ∘ (g₁ ∘ g₂), it is tried on f ∘ g₁.  One pass applies
-- r at most once at each composite; a result is not rewritten again.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
import Syntax.Free.Core as Core

module Syntax.Free.Rewrite (S : Sig) (Th : Core.Theory S) where

open import Data.Maybe.Base using (Maybe; maybe′; _<∣>_) renaming (map to mapᴹ)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂; map₂)

open import Syntax.Ty
open import Syntax.Free.Core S
import Syntax.Free.Quotient

private
  module Q = Syntax.Free.Quotient S Th
  variable
    A B C : Obj

Rule : Set
Rule = ∀ {A B C} (f : B ⇒ C) (g : A ⇒ B) → Maybe (∃ λ h → Th (f ∘ g) h)

private
  -- a replacement for f ∘ g, with the proof that it is one
  Certified : ∀ {A B C} → B ⇒ C → A ⇒ B → Set
  Certified {A = A} {C = C} f g = ∃ λ (h : A ⇒ C) → h Q.≈ f ∘ g

  direct : Rule → (f : B ⇒ C) (g : A ⇒ B) → Maybe (Certified f g)
  direct r f g = mapᴹ (map₂ (λ ax → Q.≈-sym (Q.axiom ax))) (r f g)

  search : Rule → (f : B ⇒ C) (g : A ⇒ B) → Maybe (Certified f g)
  search r f (g₁ ∘ g₂) =
    direct r f (g₁ ∘ g₂)
    <∣> mapᴹ (λ p → proj₁ p ∘ g₂ , Q.≈-trans (Q.∘-resp-≈ (proj₂ p) Q.≈-refl) Q.assoc)
             (search r f g₁)
  search r f g = direct r f g

  chosen : (f : B ⇒ C) (g : A ⇒ B) → Maybe (Certified f g) → A ⇒ C
  chosen f g = maybe′ proj₁ (f ∘ g)

  chosen-≈ : (f : B ⇒ C) (g : A ⇒ B) (m : Maybe (Certified f g)) → chosen f g m Q.≈ f ∘ g
  chosen-≈ f g (Maybe.just (_ , e)) = e
  chosen-≈ f g Maybe.nothing        = Q.≈-refl

pass : Rule → A ⇒ B → A ⇒ B
pass r id        = id
pass r (f ∘ g)   = chosen (pass r f) (pass r g) (search r (pass r f) (pass r g))
pass r (gen x)   = gen x
pass r !         = !
pass r π₁        = π₁
pass r π₂        = π₂
pass r ⟨ f , g ⟩ = ⟨ pass r f , pass r g ⟩

pass-≈ : ∀ (r : Rule) (f : A ⇒ B) → pass r f Q.≈ f
pass-≈ r id        = Q.≈-refl
pass-≈ r (f ∘ g)   = Q.≈-trans (chosen-≈ (pass r f) (pass r g) (search r (pass r f) (pass r g)))
                               (Q.∘-resp-≈ (pass-≈ r f) (pass-≈ r g))
pass-≈ r (gen _)   = Q.≈-refl
pass-≈ r !         = Q.≈-refl
pass-≈ r π₁        = Q.≈-refl
pass-≈ r π₂        = Q.≈-refl
pass-≈ r ⟨ f , g ⟩ = Q.unique (Q.≈-trans Q.project₁ (Q.≈-sym (pass-≈ r f)))
                              (Q.≈-trans Q.project₂ (Q.≈-sym (pass-≈ r g)))
