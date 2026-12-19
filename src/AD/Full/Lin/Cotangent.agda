{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The cotangent program of a morphism of Signature.Full, and the
-- theorem that what `ev` computes from it is adjoint to the semantic
-- derivative T (ADPlan.md, Stage 3b.2's goal and 3b.3).
--
--   cot f = (tan f) ᵀˢ       the transpose of the tangent, dropping
--                            zeros (Syntax.Lin.Simplify)
--
--   cot f ≈ˡ (tan f) ᵀ                              (cot≈ᵀ)
--
-- and, for t either (tan f) ᵀ or cot f, whenever `ev t = just e` and
-- the generators of `tan f` are at points of their domains:
--
--   e (x , b′) is a value for a vector a, T f x w is a value for a
--   vector u, and ⟨ a , v ⟩ ≈ ⟨ b , u ⟩,
--
-- for every cotangent b′ ∼ b, and tangent w ∼ v (`ev-adjoint`,
-- `ev-adjointᵀ`, `ev-adjointˢ`).  Composition of three theorems:
-- `ev-sem` (AD.Full.Lin.EvalSem: e computes ⟦ t ⟧ˡ), `adjoint` or
-- `adjointˢ` (AD.Full.Lin.Adjoint: t is adjoint to tan f) and `T-rel`
-- (AD.Full.Lin.Correct: tan f is T f).  When `ev t = nothing` (t
-- mentions `lscatterIx`) there is no program, and the theorem is
-- vacuous.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Full.Lin.Cotangent {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_; Σ-syntax) renaming (_×_ to _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst)
open import Algebra.Bundles using (CommutativeMonoid)

open import Syntax.Ty
open import Signature.Full using (Σ)
open import AD.Tan using (TanO)
open import AD.Full.Lin
open import AD.Full.Lin.Eval using (ev; lobj)
open import AD.Full.Lin.Emit using (cot)
open import Syntax.Free Σ using (_⇒_)
open import Syntax.Lin.Core Σ ΛFSig using (Lin)
open import Syntax.Lin.Quotient Σ ΛFSig using (_≈ˡ_)
import Syntax.Lin.Dagger Σ ΛFSig as Dagger
import Syntax.Lin.Simplify Σ ΛFSig as Simp

open import AD.Full.Lin.Adjoint Rs ops cops s₀ law
  using (module Sem; adjoint; adjointˢ)
open import AD.Full.Lin.EvalSem Rs ops cops s₀ law using (Eq; EvSem; ev-sem)
open import AD.Full.Lin.Correct Rs ops cops s₀ law using (T-rel)
open import AD.Full.Semantics Rs ops cops s₀ law using (module M)
open import AD.Linalg.Lin.Correct Rs ops s₀ law using (Rel)
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K)
open import Syntax.Lin.Space using (module Vec)
open Vec K Ty space using (Vec; dot)
open CommutativeMonoid K using (_≈_)
open M using (T)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; RefCC)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open import AD.Full.Semantics Rs ops cops s₀ law using (⟦_⟧ᴳ)
open Interpret ⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧ᴹ)

open Dagger.Transpose Λᵀ using (_ᵀ)
open Simp.Transposeˢ Λᵀ using (_ᵀˢ; ᵀˢ≈ᵀ)

cot≈ᵀ : ∀ {A B} (f : A ⇒ B) → cot f ≈ˡ (tan f) ᵀ
cot≈ᵀ f = ᵀˢ≈ᵀ (tan f)

------------------------------------------------------------------------
-- The theorem

-- For any t adjoint to `tan f` for which `ev t` is a program e.
ev-adjoint : ∀ {A B} (f : A ⇒ B) (t : Lin A (TanO B) (TanO A)) {e} → ev t ≡ just e →
  (∀ x b v → Sem.DefL (tan f) x →
     dot (TanO A) (Sem.⟦ t ⟧ˡ x b) v ≈ dot (TanO B) b (Sem.⟦ tan f ⟧ˡ x v)) →
  ∀ x b′ b w v → Sem.DefL (tan f) x → Eq (TanO B) b′ b → Rel A w v →
  Σ[ a ∈ Vec (TanO A) ] Σ[ u ∈ Vec (TanO B) ]
    (Eq (TanO A) (⟦ e ⟧ᴹ (x , b′)) a ∧ (Rel B (T f x w) u ∧ (dot (TanO A) a v ≈ dot (TanO B) b u)))
ev-adjoint f t {e} eq adj x b′ b w v d eb rv =
  Sem.⟦ t ⟧ˡ x b , Sem.⟦ tan f ⟧ˡ x v ,
  subst (EvSem t) eq (ev-sem t) x b′ b eb ,
  T-rel f x w v rv ,
  adj x b v d

-- Instances: the plain transpose and the one that drops zeros.
ev-adjointᵀ : ∀ {A B} (f : A ⇒ B) {e} → ev ((tan f) ᵀ) ≡ just e →
  ∀ x b′ b w v → Sem.DefL (tan f) x → Eq (TanO B) b′ b → Rel A w v →
  Σ[ a ∈ Vec (TanO A) ] Σ[ u ∈ Vec (TanO B) ]
    (Eq (TanO A) (⟦ e ⟧ᴹ (x , b′)) a ∧ (Rel B (T f x w) u ∧ (dot (TanO A) a v ≈ dot (TanO B) b u)))
ev-adjointᵀ f eq = ev-adjoint f ((tan f) ᵀ) eq (adjoint (tan f))

ev-adjointˢ : ∀ {A B} (f : A ⇒ B) {e} → ev (cot f) ≡ just e →
  ∀ x b′ b w v → Sem.DefL (tan f) x → Eq (TanO B) b′ b → Rel A w v →
  Σ[ a ∈ Vec (TanO A) ] Σ[ u ∈ Vec (TanO B) ]
    (Eq (TanO A) (⟦ e ⟧ᴹ (x , b′)) a ∧ (Rel B (T f x w) u ∧ (dot (TanO A) a v ≈ dot (TanO B) b u)))
ev-adjointˢ f eq = ev-adjoint f (cot f) eq (adjointˢ (tan f))
