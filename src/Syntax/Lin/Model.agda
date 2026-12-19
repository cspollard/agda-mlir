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
open import Data.Bool.Base using (Bool; true; false)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Level using (Level; _⊔_)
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
import Syntax.Lin.Simplify Σ L as Simp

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

  -- The same for domains: a term is defined at the reindexed point when
  -- the original is defined at its image (used to carry the domain of a
  -- composite's derivative, AD.Body.Lin.Domain).
  reindex-Def : (h : Γ ⇒ Θ) (t : Lin Θ X Y) (x : Ev.⟦ Γ ⟧ₒ) →
                DefL t (⟦ h ⟧ x) → DefL (reindex h t) x
  reindex-Def h idˡ         x d        = tt
  reindex-Def h (g ∘ˡ f)    x (a , b)  = reindex-Def h f x a , reindex-Def h g x b
  reindex-Def h 0ˡ          x d        = tt
  reindex-Def h (f +ˡ g)    x (a , b)  = reindex-Def h f x a , reindex-Def h g x b
  reindex-Def h π₁ˡ         x d        = tt
  reindex-Def h π₂ˡ         x d        = tt
  reindex-Def h ⟨ f , g ⟩ˡ  x (a , b)  = reindex-Def h f x a , reindex-Def h g x b
  reindex-Def h [ f , g ]ˡ  x (a , b)  = reindex-Def h f x a , reindex-Def h g x b
  reindex-Def h (lgen l p)  x d        = d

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

  -- The transpose theorem for the dagger that drops zeros
  -- (Syntax.Lin.Simplify): the same statement, for `_ᵀˢ`.  A step
  -- is not an equation of functions here, so it is proved at the level
  -- of the pairing: `Adj t f` says t is adjoint to f, and each smart
  -- constructor preserves it.  Dropping a zero is sound because the
  -- equation is for all b: a literal 0ˡ adjoint to f makes every
  -- pairing with ⟦ f ⟧ˡ vanish.
  module AdjointS (Λᵀ : ∀ {P X Y} → Λ P X Y → Lin P Y X)
    (adjΛ : ∀ {P X Y} (l : Λ P X Y) (q : Ev.⟦ P ⟧ₒ) (b : Vec Y) (v : Vec X) →
            Defᴸ l q → dot X (⟦ Λᵀ l ⟧ˡ q b) v ≈ dot Y b (⟦ l ⟧ᴸ q v)) where

    open Simp using (Zero?; zero; nonzero; zero?; compZ; plusZ; pairZ; copairZ;
                     IsPair; pair; nopair; isPair?; compN; compR; compRC; injP; plusN; plusP; projN₁; projN₂; injN; copN; compC; projC₁; projC₂; plusA; atomC₁; atomC₂; copA; isAtom; isCheap; _+ˢ_)
    open Simp.Transposeˢ Λᵀ using (_ᵀˢ)

    -- Equal pairings with every vector.  The fusion rules of
    -- Syntax.Lin.Simplify hold at this level (they are equations of
    -- functions up to the unit laws of plusV, which the model lacks),
    -- and Adj, which only sees pairings, respects it.
    _≃_ : ∀ {Γ X Y} → Lin Γ X Y → Lin Γ X Y → Set (c ⊔ ℓ)
    _≃_ {Y = Y} s t = ∀ x b v → dot Y (⟦ s ⟧ˡ x b) v ≈ dot Y (⟦ t ⟧ˡ x b) v

    mutual
      plusZ-dot : ∀ {Γ X Y} {f g : Lin Γ X Y} (vf : Zero? f) (vg : Zero? g) →
                  plusZ vf vg ≃ (f +ˡ g)
      plusZ-dot {Y = Y} (zero ≡refl) _ x b v =
        sym (trans (dot-+ˡᵛ Y _ _ v) (trans (∙-cong (dot-0ˡᵛ Y v) refl) (identityˡ _)))
      plusZ-dot {Y = Y} nonzero (zero ≡refl) x b v =
        sym (trans (dot-+ˡᵛ Y _ _ v) (trans (∙-cong refl (dot-0ˡᵛ Y v)) (identityʳ _)))
      plusZ-dot {f = f} {g} nonzero nonzero = plusN-dot f g

      plusN-dot : ∀ {Γ X Y} (f g : Lin Γ X Y) → plusN f g ≃ (f +ˡ g)
      plusN-dot idˡ         g x b v = refl
      plusN-dot (f ∘ˡ h)    g x b v = refl
      plusN-dot 0ˡ          g x b v = refl
      plusN-dot (f +ˡ h)    g x b v = refl
      plusN-dot π₁ˡ         g x b v = refl
      plusN-dot π₂ˡ         g x b v = refl
      plusN-dot ⟨ a , b ⟩ˡ  g = plusP-dot a b g (isPair? g)
      plusN-dot [ f , h ]ˡ  g x b v = refl
      plusN-dot (lgen l p)  g x b v = refl

      plusP-dot : ∀ {Γ X Y Z} (a : Lin Γ X Y) (b : Lin Γ X Z) (g : Lin Γ X (Y ⊕ Z))
                  (w : IsPair g) → plusP a b g w ≃ (⟨ a , b ⟩ˡ +ˡ g)
      plusP-dot a b g (pair c d ≡refl) x bb (v , w) =
        ∙-cong (plusZ-dot {f = a} {g = c} (zero? a) (zero? c) x bb v)
               (plusZ-dot {f = b} {g = d} (zero? b) (zero? d) x bb w)
      plusP-dot a b g nopair = plusA-dot a b g (isCheap g)

      plusA-dot : ∀ {Γ X Y Z} (a : Lin Γ X Y) (b : Lin Γ X Z) (g : Lin Γ X (Y ⊕ Z)) (t : Bool) →
                  plusA a b g t ≃ (⟨ a , b ⟩ˡ +ˡ g)
      plusA-dot a b g true x bb (v , w) =
        ∙-cong (plusZ-dot {f = a} {g = π₁ˡ ∘ˡ g} (zero? a) (zero? (π₁ˡ ∘ˡ g)) x bb v)
               (plusZ-dot {f = b} {g = π₂ˡ ∘ˡ g} (zero? b) (zero? (π₂ˡ ∘ˡ g)) x bb w)
      plusA-dot a b g false x bb v = refl

    mutual
      compN-dot : ∀ {Γ X Y Z} (f : Lin Γ Y Z) (g : Lin Γ X Y) → compN f g ≃ (f ∘ˡ g)
      compN-dot idˡ         g x b v = refl
      compN-dot π₁ˡ         g = projN₁-dot g (isPair? g)
      compN-dot π₂ˡ         g = projN₂-dot g (isPair? g)
      compN-dot ⟨ a , b ⟩ˡ  g = injN-dot a b g (zero? a) (zero? b)
      compN-dot [ a , b ]ˡ  g = copN-dot a b g (isPair? g)
      compN-dot (f ∘ˡ h)    g = compC-dot f h g
      compN-dot 0ˡ          g x b v = refl
      compN-dot (f +ˡ h)    g x b v = refl
      compN-dot (lgen l p)  g x b v = refl

      compC-dot : ∀ {Γ X Y Z W} (f : Lin Γ Y Z) (h : Lin Γ W Y) (g : Lin Γ X W) →
                  compC f h g ≃ ((f ∘ˡ h) ∘ˡ g)
      compC-dot f idˡ         g x b v = refl
      compC-dot f (h ∘ˡ h′)   g x b v = refl
      compC-dot f 0ˡ          g x b v = refl
      compC-dot f (h +ˡ h′)   g x b v = refl
      compC-dot f π₁ˡ         g = projC₁-dot f g (isPair? g)
      compC-dot f π₂ˡ         g = projC₂-dot f g (isPair? g)
      compC-dot f ⟨ a , b ⟩ˡ  g x bb v = refl
      compC-dot f [ a , b ]ˡ  g x bb v = refl
      compC-dot f (lgen l p)  g x bb v = refl

      projC₁-dot : ∀ {Γ X Y Z W} (f : Lin Γ Y Z) (g : Lin Γ X (Y ⊕ W)) (w : IsPair g) →
                   projC₁ f g w ≃ ((f ∘ˡ π₁ˡ) ∘ˡ g)
      projC₁-dot f g (pair a b ≡refl) = compN-dot f a
      projC₁-dot f g nopair = atomC₁-dot f g (isCheap g)

      atomC₁-dot : ∀ {Γ X Y Z W} (f : Lin Γ Y Z) (g : Lin Γ X (Y ⊕ W)) (t : Bool) →
                   atomC₁ f g t ≃ ((f ∘ˡ π₁ˡ) ∘ˡ g)
      atomC₁-dot f g true  = compN-dot f (π₁ˡ ∘ˡ g)
      atomC₁-dot f g false x bb v = refl

      projC₂-dot : ∀ {Γ X Y Z W} (f : Lin Γ W Z) (g : Lin Γ X (Y ⊕ W)) (w : IsPair g) →
                   projC₂ f g w ≃ ((f ∘ˡ π₂ˡ) ∘ˡ g)
      projC₂-dot f g (pair a b ≡refl) = compN-dot f b
      projC₂-dot f g nopair = atomC₂-dot f g (isCheap g)

      atomC₂-dot : ∀ {Γ X Y Z W} (f : Lin Γ W Z) (g : Lin Γ X (Y ⊕ W)) (t : Bool) →
                   atomC₂ f g t ≃ ((f ∘ˡ π₂ˡ) ∘ˡ g)
      atomC₂-dot f g true  = compN-dot f (π₂ˡ ∘ˡ g)
      atomC₂-dot f g false x bb v = refl

      projN₁-dot : ∀ {Γ X Y Z} (g : Lin Γ X (Y ⊕ Z)) (w : IsPair g) → projN₁ g w ≃ (π₁ˡ ∘ˡ g)
      projN₁-dot g (pair a b ≡refl) x bb v = refl
      projN₁-dot g nopair x bb v = refl

      projN₂-dot : ∀ {Γ X Y Z} (g : Lin Γ X (Y ⊕ Z)) (w : IsPair g) → projN₂ g w ≃ (π₂ˡ ∘ˡ g)
      projN₂-dot g (pair a b ≡refl) x bb v = refl
      projN₂-dot g nopair x bb v = refl

      injN-dot : ∀ {Γ X Y Z W} (a : Lin Γ Y Z) (b : Lin Γ Y W) (g : Lin Γ X Y)
                 (va : Zero? a) (vb : Zero? b) → injN a b g va vb ≃ (⟨ a , b ⟩ˡ ∘ˡ g)
      injN-dot a b g va (zero ≡refl) x bb (v , w) = ∙-cong (compN-dot a g x bb v) refl
      injN-dot a b g (zero ≡refl) nonzero x bb (v , w) = ∙-cong refl (compN-dot b g x bb w)
      injN-dot a b g nonzero nonzero = injP-dot a b g (isCheap g)

      injP-dot : ∀ {Γ X Y Z W} (a : Lin Γ Y Z) (b : Lin Γ Y W) (g : Lin Γ X Y) (t : Bool) →
                 injP a b g t ≃ (⟨ a , b ⟩ˡ ∘ˡ g)
      injP-dot a b g true  x bb (v , w) = ∙-cong (compN-dot a g x bb v) (compN-dot b g x bb w)
      injP-dot a b g false x bb v = refl

      copN-dot : ∀ {Γ X Y W Z} (a : Lin Γ Y Z) (b : Lin Γ W Z) (g : Lin Γ X (Y ⊕ W))
                 (w : IsPair g) → copN a b g w ≃ ([ a , b ]ˡ ∘ˡ g)
      copN-dot {Z = Z} a b g (pair c d ≡refl) x bb v =
        trans (plusZ-dot {f = compN a c} {g = compN b d} (zero? (compN a c)) (zero? (compN b d)) x bb v)
        (trans (dot-+ˡᵛ Z _ _ v)
        (trans (∙-cong (compN-dot a c x bb v) (compN-dot b d x bb v))
               (sym (dot-+ˡᵛ Z _ _ v))))
      copN-dot a b g nopair = copA-dot a b g (isCheap g)

      copA-dot : ∀ {Γ X Y W Z} (a : Lin Γ Y Z) (b : Lin Γ W Z) (g : Lin Γ X (Y ⊕ W)) (t : Bool) →
                 copA a b g t ≃ ([ a , b ]ˡ ∘ˡ g)
      copA-dot {Z = Z} a b g true x bb v =
        trans (plusZ-dot {f = compN a (π₁ˡ ∘ˡ g)} {g = compN b (π₂ˡ ∘ˡ g)}
                         (zero? (compN a (π₁ˡ ∘ˡ g))) (zero? (compN b (π₂ˡ ∘ˡ g))) x bb v)
        (trans (dot-+ˡᵛ Z _ _ v)
        (trans (∙-cong (compN-dot a (π₁ˡ ∘ˡ g) x bb v) (compN-dot b (π₂ˡ ∘ˡ g) x bb v))
               (sym (dot-+ˡᵛ Z _ _ v))))
      copA-dot a b g false x bb v = refl

    -- Reassociating a composite right operand to the left: the
    -- simplified `f ∘ h` is applied to the genuine value of `r`.
    mutual
      compR-dot : ∀ {Γ X Y Z} (f : Lin Γ Y Z) (g : Lin Γ X Y) → compR f g ≃ (f ∘ˡ g)
      compR-dot f idˡ x b v   = refl
      compR-dot f 0ˡ          = compN-dot f 0ˡ
      compR-dot f (g +ˡ g′)   = compN-dot f (g +ˡ g′)
      compR-dot f π₁ˡ         = compN-dot f π₁ˡ
      compR-dot f π₂ˡ         = compN-dot f π₂ˡ
      compR-dot f ⟨ a , b ⟩ˡ  = compN-dot f ⟨ a , b ⟩ˡ
      compR-dot f [ a , b ]ˡ  = compN-dot f [ a , b ]ˡ
      compR-dot f (lgen l p)  = compN-dot f (lgen l p)
      compR-dot f (h ∘ˡ r)    = compRC-dot f h r (isAtom (h ∘ˡ r))

      compRC-dot : ∀ {Γ X Y Z W} (f : Lin Γ Y Z) (h : Lin Γ W Y) (r : Lin Γ X W) (t : Bool) →
                   compRC f h r t ≃ (f ∘ˡ (h ∘ˡ r))
      compRC-dot f h r true  = compN-dot f (h ∘ˡ r)
      compRC-dot f h r false x b v =
        trans (compR-dot (compR f h) r x b v) (compR-dot f h x (⟦ r ⟧ˡ x b) v)

    -- t is adjoint to f, on the domain of f.
    Adj : ∀ {Γ X Y} → Lin Γ Y X → Lin Γ X Y → Set (c ⊔ ℓ ⊔ d)
    Adj {Γ} {X} {Y} t f =
      ∀ (x : Ev.⟦ Γ ⟧ₒ) (b : Vec Y) (v : Vec X) →
      DefL f x → dot X (⟦ t ⟧ˡ x b) v ≈ dot Y b (⟦ f ⟧ˡ x v)

    -- A zero adjoint kills every pairing with the image.
    adj-zero : ∀ {Γ X Y} {f : Lin Γ X Y} → Adj 0ˡ f →
               ∀ x b v → DefL f x → dot Y b (⟦ f ⟧ˡ x v) ≈ 0ᴷ
    adj-zero {X = X} a x b v d = trans (sym (a x b v d)) (dot-0ˡᵛ X v)

    comp-adj : ∀ {Γ X Y Z} {f : Lin Γ X Y} {g : Lin Γ Y Z} {tf : Lin Γ Y X} {tg : Lin Γ Z Y} →
               Adj tf f → Adj tg g → Adj (compZ (zero? tf) (zero? tg)) (g ∘ˡ f)
    comp-adj {X = X} {Y} {f = f} {g} {tf} {tg} af ag = go (zero? tf) (zero? tg)
      where
        go : (vf : Zero? tf) (vg : Zero? tg) → Adj (compZ vf vg) (g ∘ˡ f)
        go (zero ≡refl) _           x b v (df , dg) = trans (af x _ v df) (ag x b _ dg)
        go nonzero (zero ≡refl)     x b v (df , dg) =
          trans (dot-0ˡᵛ X v) (trans (sym (dot-0ˡᵛ Y (⟦ f ⟧ˡ x v))) (ag x b _ dg))
        go nonzero nonzero         x b v (df , dg) =
          trans (compR-dot tf tg x b v) (trans (af x _ v df) (ag x b _ dg))

    plus-adj : ∀ {Γ X Y} {f g : Lin Γ X Y} {tf tg : Lin Γ Y X} →
               Adj tf f → Adj tg g → Adj (plusZ (zero? tf) (zero? tg)) (f +ˡ g)
    plus-adj {X = X} {Y} {f = f} {g} {tf} {tg} af ag = go (zero? tf) (zero? tg)
      where
        go : (vf : Zero? tf) (vg : Zero? tg) → Adj (plusZ vf vg) (f +ˡ g)
        go (zero ≡refl) _ x b v (df , dg) =
          trans (ag x b v dg)
          (trans (sym (identityˡ _))
          (trans (∙-cong (sym (adj-zero {f = f} af x b v df)) refl)
                 (sym (dot-+ʳᵛ Y b _ _))))
        go nonzero (zero ≡refl) x b v (df , dg) =
          trans (af x b v df)
          (trans (sym (identityʳ _))
          (trans (∙-cong refl (sym (adj-zero {f = g} ag x b v dg)))
                 (sym (dot-+ʳᵛ Y b _ _))))
        go nonzero nonzero x b v (df , dg) =
          trans (plusN-dot tf tg x b v)
          (trans (dot-+ˡᵛ X _ _ v)
          (trans (∙-cong (af x b v df) (ag x b v dg))
                 (sym (dot-+ʳᵛ Y b _ _))))

    -- The transpose of a copairing is a pairing.
    pair-adj : ∀ {Γ X Y Z} {f : Lin Γ X Z} {g : Lin Γ Y Z} {tf : Lin Γ Z X} {tg : Lin Γ Z Y} →
               Adj tf f → Adj tg g → Adj (pairZ (zero? tf) (zero? tg)) [ f , g ]ˡ
    pair-adj {Z = Z} {f = f} {g} {tf} {tg} af ag = go (zero? tf) (zero? tg)
      where
        -- ⟦ 0ˡ ⟧ˡ at X ⊕ Y is the pair of zeros, so the cases agree
        go : (vf : Zero? tf) (vg : Zero? tg) → Adj (pairZ vf vg) [ f , g ]ˡ
        go (zero ≡refl) (zero ≡refl) x b (v , w) (df , dg) =
          trans (∙-cong (af x b v df) (ag x b w dg)) (sym (dot-+ʳᵛ Z b _ _))
        go (zero ≡refl) nonzero x b (v , w) (df , dg) =
          trans (∙-cong (af x b v df) (ag x b w dg)) (sym (dot-+ʳᵛ Z b _ _))
        go nonzero _ x b (v , w) (df , dg) =
          trans (∙-cong (af x b v df) (ag x b w dg)) (sym (dot-+ʳᵛ Z b _ _))

    -- The transpose of a pairing is a copairing; two zero components
    -- give 0ˡ, not the sum of two zeros.
    copair-adj : ∀ {Γ X Y Z} {f : Lin Γ X Y} {g : Lin Γ X Z} {tf : Lin Γ Y X} {tg : Lin Γ Z X} →
                 Adj tf f → Adj tg g → Adj (copairZ (zero? tf) (zero? tg)) ⟨ f , g ⟩ˡ
    copair-adj {X = X} {Y} {Z} {f = f} {g} {tf} {tg} af ag = go (zero? tf) (zero? tg)
      where
        go : (vf : Zero? tf) (vg : Zero? tg) → Adj (copairZ vf vg) ⟨ f , g ⟩ˡ
        go (zero ≡refl) (zero ≡refl) x (b , c) v (df , dg) =
          trans (dot-0ˡᵛ X v)
                (sym (trans (∙-cong (adj-zero {f = f} af x b v df) (adj-zero {f = g} ag x c v dg))
                            (identityˡ _)))
        go (zero ≡refl) nonzero x (b , c) v (df , dg) =
          trans (ag x c v dg)
                (sym (trans (∙-cong (adj-zero {f = f} af x b v df) refl) (identityˡ _)))
        go nonzero (zero ≡refl) x (b , c) v (df , dg) =
          trans (af x b v df)
                (sym (trans (∙-cong refl (adj-zero {f = g} ag x c v dg)) (identityʳ _)))
        go nonzero nonzero x (b , c) v (df , dg) =
          trans (dot-+ˡᵛ X _ _ v) (∙-cong (af x b v df) (ag x c v dg))

    adjointˢ : ∀ {Γ X Y} (f : Lin Γ X Y) → Adj (f ᵀˢ) f
    adjointˢ idˡ x b v _ = refl
    adjointˢ (g ∘ˡ f) = comp-adj {f = f} {g = g} {tf = f ᵀˢ} {tg = g ᵀˢ} (adjointˢ f) (adjointˢ g)
    adjointˢ {X = X} {Y} 0ˡ x b v _ = trans (dot-0ˡᵛ X v) (sym (dot-0ʳᵛ Y b))
    adjointˢ (f +ˡ g) = plus-adj {f = f} {g = g} {tf = f ᵀˢ} {tg = g ᵀˢ} (adjointˢ f) (adjointˢ g)
    adjointˢ {X = A ⊕ B} {A} π₁ˡ x b (v , w) _ =
      trans (∙-cong refl (dot-0ˡᵛ B w)) (identityʳ _)
    adjointˢ {X = A ⊕ B} {B} π₂ˡ x b (v , w) _ =
      trans (∙-cong (dot-0ˡᵛ A v) refl) (identityˡ _)
    adjointˢ ⟨ f , g ⟩ˡ = copair-adj {f = f} {g = g} {tf = f ᵀˢ} {tg = g ᵀˢ} (adjointˢ f) (adjointˢ g)
    adjointˢ [ f , g ]ˡ = pair-adj {f = f} {g = g} {tf = f ᵀˢ} {tg = g ᵀˢ} (adjointˢ f) (adjointˢ g)
    adjointˢ {X = X} {Y} (lgen l p) x b v dl =
      subst (λ u → dot X u v ≈ _) (≡sym (reindex-sem p (Λᵀ l) x b)) (adjΛ l (⟦ p ⟧ x) b v dl)
