{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The emitted reverse derivative `Rᵉ` over `Σˢ = Full ⊕ Scan` is the
-- transpose of `T` on the linear domain `DefL (tan f) x`:
--
--   rev-adjointᵉ : Rᵉ f ≡ just r → DefL (tan f) x →
--                  M.dot A (⟦ r ⟧ˢ (x , b)) v ≈ M.dot B b (T f x v)
--
-- Reuses `L1`, `L2`, `rel-self`, `toCot-eq`, `bindInv` from
-- `AD.Full.Lin.EmitCorrect` directly (since `M.dot` is definitionally
-- identical for `Full` and `Σˢ`).
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Scan.Lin.EmitCorrect {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; subst)

open import Syntax.Ty using (Obj; 𝟙; ‵_; _×_)
open import AD.Tan using (TanO)
open import Signature.Scan using (Σˢ; embedFull)
open import Syntax.Free Σˢ using (_⇒_)
open import AD.Scan.Lin using (tan)
open import AD.Scan.Lin.Eval using (ev)
open import AD.Scan.Lin.Emit using (cot; Rᵉ; toCot; fromCot)
open import AD.Scan.Semantics Rs ops cops s₀ law using (⟦_⟧ᴳ; module M)
import AD.Full.Semantics Rs ops cops s₀ law as FullSem
open import AD.Scan.Lin.Adjoint Rs ops cops s₀ law using (module Sem; adjointˢ)
open import AD.Scan.Lin.Correct Rs ops cops s₀ law using (T-rel)
open import AD.Scan.Lin.EvalSem Rs ops cops s₀ law using (Eq; EvSem; ev-sem; embedFull-sem)
import AD.Full.Lin.Emit as FEm
import AD.Full.Lin.EmitCorrect Rs ops cops s₀ law as FEC
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K)
open import Syntax.Lin.Space using (module Vec)
open Vec K _ space using (dot)
open CommutativeMonoid K using (_≈_; trans; sym)
open Semiring (Rs s₀) using (reflexive)
open M using (T)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; RefCC)
open import Syntax.Free.Universal Σˢ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open Interpret ⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧ˢ)

private
  dot-≡ : ∀ A x y → M.dot A x y ≡ FullSem.M.dot A x y
  dot-≡ 𝟙       _         _         = refl
  dot-≡ (‵ t)   _         _         = refl
  dot-≡ (A × B) (x₁ , x₂) (y₁ , y₂) =
    cong₂ (Semiring._+_ (Rs s₀)) (dot-≡ A x₁ y₁) (dot-≡ B x₂ y₂)
    where open import Relation.Binary.PropositionalEquality.Core using (cong₂)

rev-adjoint : ∀ {A B} (f : A ⇒ B) {e} → ev (cot f) ≡ just e →
  ∀ x b v → Sem.DefL (tan f) x →
  M.dot A (⟦ fromCot A ⟧ˢ (⟦ e ⟧ˢ (x , ⟦ toCot B ⟧ˢ b))) v ≈ M.dot B b (T f x v)
rev-adjoint {A} {B} f {e} eq x b v d =
  let bEq = subst (λ y → Eq (TanO B) y (FEC.toVecO B b))
                  (≡.sym (embedFull-sem (FEm.toCot B) b))
                  (FEC.toCot-eq B b)
      eEq = subst (EvSem (cot f)) eq (ev-sem (cot f)) x (⟦ toCot B ⟧ˢ b) (FEC.toVecO B b) bEq
      a   = Sem.⟦ cot f ⟧ˡ x (FEC.toVecO B b)
      u   = Sem.⟦ tan f ⟧ˡ x (FEC.toVecO A v)
      rT  = T-rel f x v (FEC.toVecO A v) (FEC.rel-self A v)
      adj = adjointˢ (tan f) x (FEC.toVecO B b) (FEC.toVecO A v) d
  in trans (reflexive (cong (λ y → M.dot A y v) (embedFull-sem (FEm.fromCot A) (⟦ e ⟧ˢ (x , ⟦ toCot B ⟧ˢ b)))))
    (trans (reflexive (dot-≡ A _ v))
      (trans (FEC.L1 A (⟦ e ⟧ˢ (x , ⟦ toCot B ⟧ˢ b)) a v eEq)
        (trans adj
          (trans (sym (FEC.L2 B b (T f x v) u rT))
                 (reflexive (≡.sym (dot-≡ B b (T f x v))))))))
  where import Relation.Binary.PropositionalEquality.Core as ≡

rev-adjointᵉ : ∀ {A B} (f : A ⇒ B) {r} → Rᵉ f ≡ just r →
  ∀ x b v → Sem.DefL (tan f) x →
  M.dot A (⟦ r ⟧ˢ (x , b)) v ≈ M.dot B b (T f x v)
rev-adjointᵉ {A} {B} f eq x b v d =
  let p = FEC.bindInv (ev (cot f)) (λ e → fromCot A FS.∘ e FS.∘ FS.⟨ FS.π₁ , toCot B FS.∘ FS.π₂ ⟩) eq
  in subst (λ r′ → M.dot A (⟦ r′ ⟧ˢ (x , b)) v ≈ M.dot B b (T f x v))
           (proj₂ (proj₂ p))
           (rev-adjoint f (proj₁ (proj₂ p)) x b v d)
  where
    import Syntax.Free Σˢ as FS
    import Relation.Binary.PropositionalEquality.Core as ≡
