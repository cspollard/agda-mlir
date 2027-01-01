{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Domain of the linear part of forward mode over `Σˢ = Full ⊕ Scan`:
--
--   Def-tan : M.Def f x → Sem.DefL (tan f) x
--
-- and therefore the emitted reverse mode `Rᵉ` is the transpose of `T`
-- on the specification's domain:
--
--   rev-adjoint-Def : Rᵉ f ≡ just r → M.Def f x →
--                     M.dot A (⟦ r ⟧ˢ (x , b)) v ≈ M.dot B b (T f x v)
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Signature.Cmp using (CmpOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Scan.Lin.Domain {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (cops : CmpOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Empty using (⊥-elim)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Syntax.Ty using (Obj; _×_)
open import Signature.Full using (Σ)
open import Signature.Scan using (Scan; scan; scanRev; Σˢ; Tape)
import Syntax.Free Σ as F
open import Syntax.Free Σˢ using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)
import AD.Full.Lin as FL
open import AD.Scan.Lin
open import AD.Scan.Lin.Emit using (Rᵉ)
open import AD.Scan.Semantics Rs ops cops s₀ law
  using (⟦_⟧ᴳ; Defᴳ; DefScan; tailTape; headLastTape; scanTape; module M)
import AD.Full.Semantics Rs ops cops s₀ law as FullSem
import AD.Full.Lin.Adjoint Rs ops cops s₀ law as FullAdj
import AD.Full.Lin.Domain Rs ops cops s₀ law as FullDom
open import AD.Scan.Lin.Adjoint Rs ops cops s₀ law using (⟦_⟧ᴸ; Defᴸ; DefScanL; module Sem)
open import AD.Scan.Lin.EmitCorrect Rs ops cops s₀ law using (rev-adjointᵉ)
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K)
open CommutativeMonoid K using (_≈_)
open M using (T)

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ; RefCC)
open import Syntax.Free.Universal Σˢ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open Interpret ⟦_⟧ᴳ using () renaming (⟦_⟧ to ⟦_⟧ˢ)
import Syntax.Lin.SubstSem Σ Σˢ FL.ΛF ΛΣˢ Emb.hF Emb.kF K space ⟦_⟧ᵀ as SF

private
  DefScan-tan : ∀ {Q X S} (n : ℕ) (step : Q × (X × S) F.⇒ S) x →
                DefScan n step x → DefScanL n step x
  DefScan-tan zero    step _             _            = tt
  DefScan-tan {X = X} (suc m) step (p , xs , s₀) (defM , def) =
    DefScan-tan m step (p , tailTape X xs , s₀) defM , FullDom.Def-tan step _ def

Defᴳ-tan : ∀ {A B} (σ : Σˢ A B) (x : ⟦ A ⟧ₒ) → Defᴳ σ x → Sem.DefL (Dᴸ σ) x
Defᴳ-tan (inj₁ σ) x d =
  SF.embL-Def FullSem.⟦_⟧ᴳ FullAdj.⟦_⟧ᴸ FullAdj.Defᴸ ⟦_⟧ᴳ ⟦_⟧ᴸ Defᴸ
    (λ _ _ → refl) (λ _ _ _ → refl) (λ _ _ e → e) (FL.Dᴸ σ) x (FullDom.Defᴳ-tan σ x d)
Defᴳ-tan (inj₂ (scan n step)) x d = DefScan-tan n step x d
Defᴳ-tan (inj₂ (scanRev n r)) x (lift ⊥p) = ⊥-elim ⊥p

Def-tan : ∀ {A B} (f : A ⇒ B) (x : ⟦ A ⟧ₒ) → M.Def f x → Sem.DefL (tan f) x
Def-tan id        x d         = tt
Def-tan (g ∘ f)   x (df , dg) = Def-tan f x df , Sem.reindex-Def f (tan g) x (Def-tan g _ dg)
Def-tan (gen σ)   x d         = Defᴳ-tan σ x d
Def-tan !         x d         = tt
Def-tan π₁        x d         = tt
Def-tan π₂        x d         = tt
Def-tan ⟨ f , g ⟩ x (df , dg) = Def-tan f x df , Def-tan g x dg

rev-adjoint-Def : ∀ {A B} (f : A ⇒ B) {r} → Rᵉ f ≡ just r →
  ∀ x b v → M.Def f x → M.dot A (⟦ r ⟧ˢ (x , b)) v ≈ M.dot B b (T f x v)
rev-adjoint-Def f eq x b v d = rev-adjointᵉ f eq x b v (Def-tan f x d)
