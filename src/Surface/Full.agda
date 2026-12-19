{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Surface syntax over the full signature Σ = (Body ⊕ Cmp) ⊕ (Linalg ⊕
-- Iota) (Signature.Full): the terms of Syntax.Term Σ, the scalar
-- bodies, and the tensor operations of Surface.Tensor, each generator
-- injected into Σ.  These are the pure parts of effectful programs
-- (Syntax.Prog.Term).  Other Σ programs enter terms with `call`, and
-- Linalg programs with `call (lin f)`.
------------------------------------------------------------------------

module Surface.Full where

open import Data.Sum.Base using (inj₁; inj₂)

open import Signature.Linalg using (Linalg)
open import Signature.Full using (Σ)
import Syntax.Free Linalg as FL
import Syntax.Free Σ as FΣ
open import Syntax.Free.Subst Linalg Σ using (rename)

-- A Linalg program as a program over Σ.
lin : ∀ {A B} → A FL.⇒ B → A FΣ.⇒ B
lin = rename (λ g → inj₂ (inj₁ g))

open import Syntax.Term Σ public
open import Surface.Body public
open import Surface.Tensor Σ (λ g → inj₂ (inj₁ g)) lin public
