{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Evaluating a linear term over Body at a direction, as a morphism of
-- Body (ADPlan.md, Stage 3b.2): the syntactic `ev` of
-- AD.Body.Lin.Correct, without the semantic parameters.  It is what the
-- body of an emitted `map` is made of: the tangent and the cotangent of
-- a scalar body are `ev (tan b)` and `ev ((tan b)ᵀ)`.
--
-- Tensors do not occur in a body, so the object of a direction is
-- `lobj`, with the tensor case a placeholder (the terminal object, and
-- `!` for its zero and sum): `ev` is only correct on terms whose
-- objects are scalar (its correctness statement, still to do in 3b.2, carries that predicate).
------------------------------------------------------------------------

module AD.Body.Lin.Eval where

open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉) renaming (_⊕_ to _⊕ˡ_)
open import Signature.Arith using (S; add; mul; const)
open import Signature.Real using (Body; sub; div)
open import Syntax.Free Body as F hiding (Δ)
open import AD.Body.Lin
open import Syntax.Lin.Core Body ΛBSig

private
  variable
    Γ : Obj
    X Y : LObj Ty

-- The object of a direction.
lobj : LObj Ty → Obj
lobj 𝟘                  = 𝟙
lobj ⌈ scalar s ⌉       = ‵ scalar s
lobj ⌈ tensor P s ⌉     = 𝟙
lobj (X ⊕ˡ Y)           = lobj X × lobj Y

b₀ : ∀ s {A} → A ⇒ S s
b₀ s = gen (inj₁ (const s 0)) ∘ !

addB : ∀ s → S s × S s ⇒ S s
addB s = gen (inj₁ (add s))

zeroO : ∀ Y {A} → A ⇒ lobj Y
zeroO 𝟘                 = !
zeroO ⌈ scalar s ⌉      = b₀ s
zeroO ⌈ tensor P s ⌉    = !
zeroO (X ⊕ˡ Y)          = ⟨ zeroO X , zeroO Y ⟩

plusO : ∀ Y → lobj Y × lobj Y ⇒ lobj Y
plusO 𝟘                 = !
plusO ⌈ scalar s ⌉      = addB s
plusO ⌈ tensor P s ⌉    = !
plusO (X ⊕ˡ Y)          = ⟨ plusO X ∘ ⟨ π₁ ∘ π₁ , π₁ ∘ π₂ ⟩ , plusO Y ∘ ⟨ π₂ ∘ π₁ , π₂ ∘ π₂ ⟩ ⟩

evΛ : ∀ {P X Y Γ} → ΛB P X Y → Γ ⇒ P → Γ × lobj X ⇒ lobj Y
evΛ (mulL s)      p = gen (inj₁ (mul s)) ∘ ⟨ p ∘ π₁ , π₂ ⟩
evΛ (mulR s)      p = gen (inj₁ (mul s)) ∘ ⟨ π₂ , p ∘ π₁ ⟩
evΛ (divR s {fl}) p = gen (inj₂ (div s {fl})) ∘ ⟨ π₂ , p ∘ π₁ ⟩
evΛ (negl s {fl}) p = gen (inj₂ (sub s {fl})) ∘ ⟨ b₀ s , π₂ ⟩
evΛ (subl s {fl}) p = gen (inj₂ (sub s {fl})) ∘ ⟨ π₁ ∘ π₂ , π₂ ∘ π₂ ⟩

ev : Lin Γ X Y → Γ × lobj X ⇒ lobj Y
ev idˡ           = π₂
ev (g ∘ˡ f)      = ev g ∘ ⟨ π₁ , ev f ⟩
ev 0ˡ            = zeroO _ ∘ !
ev (f +ˡ g)      = plusO _ ∘ ⟨ ev f , ev g ⟩
ev π₁ˡ           = π₁ ∘ π₂
ev π₂ˡ           = π₂ ∘ π₂
ev ⟨ f , g ⟩ˡ    = ⟨ ev f , ev g ⟩
ev [ f , g ]ˡ    = plusO _ ∘ ⟨ ev f ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩ , ev g ∘ ⟨ π₁ , π₂ ∘ π₂ ⟩ ⟩
ev (lgen l p)    = evΛ l p
