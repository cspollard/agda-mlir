{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A semantic model of the linear fibre language in Sets, and the
-- transpose theorem, proved once for all terms:
--
--   ⟨ ⟦ fᵀ ⟧ x b , v ⟩  ≈  ⟨ b , ⟦ f ⟧ x v ⟩
--
-- Each linear generator is interpreted as a function reading the primal
-- value; the pairing is that of a Syntax.Lin.Space.  The theorem needs
-- the same equation for each generator's transpose (`adjΛ`), and
-- nothing about the generators beyond it: the monoid and biproduct
-- structure is handled here.  A generator's equation may need its
-- primal argument to be in a domain (a division needs a non-zero
-- divisor): `Defᴸ l q` is that condition, `DefL f x` the conjunction
-- over the generators of a term, and the theorem asks for `DefL f x`,
-- as the derivative theorems do for `Def` (AD.Reverse.Correct).  This is the specification reverse mode is
-- proved against (ADPlan.md, Stage 3).
------------------------------------------------------------------------

open import Algebra.Bundles using (CommutativeMonoid)
open import Syntax.Sig using (Sig)
open import Syntax.Ty using (Ty; Obj)
open import Syntax.Lin.Obj
open import Syntax.Lin.Space using (Space; module Vec)

module Syntax.Lin.Model {c ℓ} (Σ : Sig) (L : LinSig) (K : CommutativeMonoid c ℓ)
  (S : Space K (LinSig.Base L)) (V′ : Ty → Set c) where

open LinSig L
open CommutativeMonoid K renaming (Carrier to Kᶜ; _∙_ to _⊞_; ε to 0ᴷ)
open Vec K Base S
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Level using (Level)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; cong; cong₂; subst)
  renaming (refl to ≡refl; trans to ≡trans; sym to ≡sym)

open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Category.Monoidal.Instance.Sets using (module Product)
import Level

open import Syntax.Free Σ using (_⇒_; _∘_)
open import Syntax.Lin.Core Σ L
open import Syntax.Lin.Quotient Σ L
import Syntax.Lin.Dagger Σ L as Dagger

SetsCC : CartesianCategory (Level.suc c) c c
SetsCC = record { U = Sets c ; cartesian = Product.Sets-is }

import Syntax.Free.Universal Σ SetsCC V′ as Ev

private
  variable
    Γ Θ : Obj
    X Y Z : LObj Base

module Semantics {d : Level} (⟦_⟧ᴳ : Ev.Gens)
  (⟦_⟧ᴸ : ∀ {P X Y} → Λ P X Y → Ev.⟦ P ⟧ₒ → Vec X → Vec Y)
  (Defᴸ : ∀ {P X Y} → Λ P X Y → Ev.⟦ P ⟧ₒ → Set d) where

  open Ev.Interpret ⟦_⟧ᴳ using (⟦_⟧)

  ⟦_⟧ˡ : ∀ {Γ X Y} → Lin Γ X Y → Ev.⟦ Γ ⟧ₒ → Vec X → Vec Y
  ⟦ idˡ ⟧ˡ         x v = v
  ⟦ g ∘ˡ f ⟧ˡ      x v = ⟦ g ⟧ˡ x (⟦ f ⟧ˡ x v)
  ⟦ 0ˡ {Y = Y} ⟧ˡ  x v = zeroV Y
  ⟦ _+ˡ_ {Y = Y} f g ⟧ˡ x v = plusV Y (⟦ f ⟧ˡ x v) (⟦ g ⟧ˡ x v)
  ⟦ π₁ˡ ⟧ˡ         x v = proj₁ v
  ⟦ π₂ˡ ⟧ˡ         x v = proj₂ v
  ⟦ ⟨ f , g ⟩ˡ ⟧ˡ  x v = ⟦ f ⟧ˡ x v , ⟦ g ⟧ˡ x v
  ⟦ [_,_]ˡ {Z = Z} f g ⟧ˡ x v = plusV Z (⟦ f ⟧ˡ x (proj₁ v)) (⟦ g ⟧ˡ x (proj₂ v))
  ⟦ lgen l p ⟧ˡ    x v = ⟦ l ⟧ᴸ (⟦ p ⟧ x) v

  -- The domain of a term at a primal point: every generator met is at
  -- a point of its domain.
  DefL : ∀ {Γ X Y} → Lin Γ X Y → Ev.⟦ Γ ⟧ₒ → Set d
  DefL idˡ         x = ⊤
  DefL (g ∘ˡ f)    x = DefL f x × DefL g x
  DefL 0ˡ          x = ⊤
  DefL (f +ˡ g)    x = DefL f x × DefL g x
  DefL π₁ˡ         x = ⊤
  DefL π₂ˡ         x = ⊤
  DefL ⟨ f , g ⟩ˡ  x = DefL f x × DefL g x
  DefL [ f , g ]ˡ  x = DefL f x × DefL g x
  DefL (lgen l p)  x = Defᴸ l (⟦ p ⟧ x)

  -- Reindexing is substitution of the primal argument.
  reindex-sem : (h : Γ ⇒ Θ) (t : Lin Θ X Y) (x : Ev.⟦ Γ ⟧ₒ) (v : Vec X) →
                ⟦ reindex h t ⟧ˡ x v ≡ ⟦ t ⟧ˡ (⟦ h ⟧ x) v
  reindex-sem h idˡ         x v = ≡refl
  reindex-sem h (g ∘ˡ f)    x v =
    ≡trans (reindex-sem h g x _) (cong (⟦ g ⟧ˡ (⟦ h ⟧ x)) (reindex-sem h f x v))
  reindex-sem h 0ˡ          x v = ≡refl
  reindex-sem {Y = Y} h (f +ˡ g) x v =
    cong₂ (plusV Y) (reindex-sem h f x v) (reindex-sem h g x v)
  reindex-sem h π₁ˡ         x v = ≡refl
  reindex-sem h π₂ˡ         x v = ≡refl
  reindex-sem h ⟨ f , g ⟩ˡ  x v = cong₂ _,_ (reindex-sem h f x v) (reindex-sem h g x v)
  reindex-sem {Y = Y} h [ f , g ]ˡ x v =
    cong₂ (plusV Y) (reindex-sem h f x (proj₁ v)) (reindex-sem h g x (proj₂ v))
  reindex-sem h (lgen l p)  x v = ≡refl

  -- The transpose theorem.
  module Adjoint (Λᵀ : ∀ {P X Y} → Λ P X Y → Lin P Y X)
    (adjΛ : ∀ {P X Y} (l : Λ P X Y) (q : Ev.⟦ P ⟧ₒ) (b : Vec Y) (v : Vec X) →
            Defᴸ l q → dot X (⟦ Λᵀ l ⟧ˡ q b) v ≈ dot Y b (⟦ l ⟧ᴸ q v)) where

    open Dagger.Transpose Λᵀ using (_ᵀ)

    adjoint : ∀ {Γ X Y} (f : Lin Γ X Y) (x : Ev.⟦ Γ ⟧ₒ) (b : Vec Y) (v : Vec X) →
              DefL f x → dot X (⟦ f ᵀ ⟧ˡ x b) v ≈ dot Y b (⟦ f ⟧ˡ x v)
    adjoint idˡ x b v _ = refl
    adjoint (g ∘ˡ f) x b v (df , dg) = trans (adjoint f x _ v df) (adjoint g x b _ dg)
    adjoint {X = X} {Y} 0ˡ x b v _ = trans (dot-0ˡᵛ X v) (sym (dot-0ʳᵛ Y b))
    adjoint {X = X} {Y} (f +ˡ g) x b v (df , dg) =
      trans (dot-+ˡᵛ X _ _ v)
      (trans (∙-cong (adjoint f x b v df) (adjoint g x b v dg))
             (sym (dot-+ʳᵛ Y b _ _)))
    adjoint {X = A ⊕ B} {A} π₁ˡ x b (v , w) _ =
      trans (∙-cong refl (dot-0ˡᵛ B w)) (identityʳ _)
    adjoint {X = A ⊕ B} {B} π₂ˡ x b (v , w) _ =
      trans (∙-cong (dot-0ˡᵛ A v) refl) (identityˡ _)
    adjoint {X = X} ⟨ f , g ⟩ˡ x (b , c) v (df , dg) =
      trans (dot-+ˡᵛ X _ _ v) (∙-cong (adjoint f x b v df) (adjoint g x c v dg))
    adjoint {Y = Z} [ f , g ]ˡ x b (v , w) (df , dg) =
      trans (∙-cong (adjoint f x b v df) (adjoint g x b w dg)) (sym (dot-+ʳᵛ Z b _ _))
    adjoint {X = X} {Y} (lgen l p) x b v dl =
      subst (λ u → dot X u v ≈ _) (≡sym (reindex-sem p (Λᵀ l) x b)) (adjΛ l (⟦ p ⟧ x) b v dl)
