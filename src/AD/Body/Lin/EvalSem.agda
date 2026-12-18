{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- `ev` computes the semantics of a linear term over Body (ADPlan.md,
-- Stage 3b.2): for a term t with every object scalar (AD.Body.Lin.Scalar:
-- `okT t`, which holds for `tan f` and `(tan f)ᵀ`),
--
--   ⟦ ev t ⟧ (x , cv v)  ≡  cv (⟦ t ⟧ˡ x v)
--
-- where ⟦_⟧ˡ is the model of AD.Body.Lin.Adjoint and `cv` reads a
-- vector of the model as an element of the semantics of `lobj`.  No law
-- of the scalars is used: every case is a computation.
------------------------------------------------------------------------

open import Algebra.Bundles using (Semiring)
open import Syntax.Ty using (Scalar)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulReal)

module AD.Body.Lin.EvalSem {c ℓ ℓ₂} (Rs : Scalar → Semiring c ℓ)
  (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
  (s₀ : Scalar) (law : LawfulReal Rs ops s₀ ℓ₂) where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)

open import Syntax.Ty
open import Syntax.Lin.Obj using (LObj; 𝟘; ⌈_⌉) renaming (_⊕_ to _⊕ˡ_)
open import Syntax.Lin.Space using (module Vec)
open import Signature.Real using (Body)
open import Syntax.Free Body hiding (Δ)
open import AD.Body.Lin
open import AD.Body.Lin.Eval
open import AD.Body.Lin.Scalar
import AD.Tan

private
  Raw : Scalar → _
  Raw s = Semiring.rawSemiring (Rs s)

open import Semantics.Reference Raw using (⟦_⟧ᵀ)
open Signature.Real.Reference Raw (ops) using (⟦_⟧; ⟦_⟧ᴳ; ⟦_⟧ₒ)
open import AD.Body.Lin.Adjoint Rs ops s₀ law using (space; K; zeroᵇ)
  renaming (module Sem to BSem)
open Vec K Ty space using (Vec; zeroV; plusV)
open import Syntax.Lin.Core Body ΛBSig

-- A vector as a value of the object `lobj X` (a tensor, which a body
-- never has, as the point).
cv : ∀ X → Vec X → ⟦ lobj X ⟧ₒ
cv 𝟘                 _       = tt
cv ⌈ scalar s ⌉      v       = v
cv ⌈ tensor P s ⌉    _       = tt
cv (X ⊕ˡ Y)          (a , b) = cv X a , cv Y b

zero-ev : ∀ Y {A} (x : ⟦ A ⟧ₒ) → True (sc Y) → ⟦ zeroO Y {A} ⟧ x ≡ cv Y (zeroV Y)
zero-ev 𝟘                 x _ = refl
zero-ev ⌈ scalar s ⌉      x _ = refl
zero-ev ⌈ tensor P s ⌉    x ()
zero-ev (X ⊕ˡ Y)          x o =
  cong₂ _,_ (zero-ev X x (&-fst {sc X} o)) (zero-ev Y x (&-snd {sc X} o))

plus-ev : ∀ Y (a b : Vec Y) → True (sc Y) → ⟦ plusO Y ⟧ (cv Y a , cv Y b) ≡ cv Y (plusV Y a b)
plus-ev 𝟘                 a b _ = refl
plus-ev ⌈ scalar s ⌉      a b _ = refl
plus-ev ⌈ tensor P s ⌉    a b ()
plus-ev (X ⊕ˡ Y)          (a₁ , a₂) (b₁ , b₂) o =
  cong₂ _,_ (plus-ev X a₁ b₁ (&-fst {sc X} o)) (plus-ev Y a₂ b₂ (&-snd {sc X} o))

ev-gen : ∀ {P X Y Γ} (l : ΛB P X Y) (p : Γ ⇒ P) (x : ⟦ Γ ⟧ₒ) (v : Vec X) →
         ⟦ evΛ l p ⟧ (x , cv X v) ≡ cv Y (BSem.⟦ lgen l p ⟧ˡ x v)
ev-gen (mulL s)      p x v = refl
ev-gen (mulR s)      p x v = refl
ev-gen (divR s)      p x v = refl
ev-gen (negl s)      p x v = refl
ev-gen (subl s)      p x (v , w) = refl

ev-sem : ∀ {Γ X Y} (t : Lin Γ X Y) → True (okT t) → ∀ (x : ⟦ Γ ⟧ₒ) (v : Vec X) →
         ⟦ ev t ⟧ (x , cv X v) ≡ cv Y (BSem.⟦ t ⟧ˡ x v)
ev-sem {X = X} {Y} idˡ o x v = refl
ev-sem {X = X} {Y} (g ∘ˡ f) o x v =
  trans (cong (λ w → ⟦ ev g ⟧ (x , w)) (ev-sem f (&-snd {okT g} s) x v))
        (ev-sem g (&-fst {okT g} s) x _)
  where s = okT-str (g ∘ˡ f) o
ev-sem {Γ = Γ} {X = X} {Y} 0ˡ o x v = zero-ev Y {𝟙} tt (okT-tgt (0ˡ {Γ = Γ} {X = X} {Y = Y}) o)
ev-sem {Γ = Γ} {X = X} {Y} (f +ˡ g) o x v =
  trans (cong₂ (λ a b → ⟦ plusO Y ⟧ (a , b))
               (ev-sem f (&-fst {okT f} s) x v) (ev-sem g (&-snd {okT f} s) x v))
        (plus-ev Y _ _ (okT-tgt (f +ˡ g) o))
  where s = okT-str (f +ˡ g) o
ev-sem π₁ˡ o x v = refl
ev-sem π₂ˡ o x v = refl
ev-sem ⟨ f , g ⟩ˡ o x v =
  cong₂ _,_ (ev-sem f (&-fst {okT f} s) x v) (ev-sem g (&-snd {okT f} s) x v)
  where s = okT-str ⟨ f , g ⟩ˡ o
ev-sem {X = X ⊕ˡ Y′} {Z} [ f , g ]ˡ o x (v , w) =
  trans (cong₂ (λ a b → ⟦ plusO Z ⟧ (a , b))
               (ev-sem f (&-fst {okT f} s) x v) (ev-sem g (&-snd {okT f} s) x w))
        (plus-ev Z _ _ (okT-tgt [ f , g ]ˡ o))
  where s = okT-str [ f , g ]ˡ o
ev-sem (lgen l p) o x v = ev-gen l p x v

-- The two instances that bodies use: the tangent and the cotangent of
-- a Body morphism with scalar source.
open import AD.Body.Lin.Tangent using (tan)
import Syntax.Lin.Dagger Body ΛBSig as D
open D.Transpose Λᵀ using (_ᵀ)
import Syntax.Lin.Simplify Body ΛBSig as BSimp
open BSimp.Transposeˢ Λᵀ using (_ᵀˢ)
open import AD.Body.Lin.ScalarS using (okT-ᵀˢ)

ev-tan : ∀ {A B} (f : A ⇒ B) → True (scO A) → ∀ (x : ⟦ A ⟧ₒ) (v : Vec (AD.Tan.TanO A)) →
         ⟦ ev (tan f) ⟧ (x , cv (AD.Tan.TanO A) v) ≡ cv (AD.Tan.TanO B) (BSem.⟦ tan f ⟧ˡ x v)
ev-tan f a = ev-sem (tan f) (okT-tan f a)

ev-tanᵀ : ∀ {A B} (f : A ⇒ B) → True (scO A) → ∀ (x : ⟦ A ⟧ₒ) (v : Vec (AD.Tan.TanO B)) →
          ⟦ ev ((tan f) ᵀ) ⟧ (x , cv (AD.Tan.TanO B) v) ≡ cv (AD.Tan.TanO A) (BSem.⟦ (tan f) ᵀ ⟧ˡ x v)
ev-tanᵀ f a = ev-sem ((tan f) ᵀ) (okT-tanᵀ f a)

ev-tanᵀˢ : ∀ {A B} (f : A ⇒ B) → True (scO A) → ∀ (x : ⟦ A ⟧ₒ) (v : Vec (AD.Tan.TanO B)) →
           ⟦ ev ((tan f) ᵀˢ) ⟧ (x , cv (AD.Tan.TanO B) v) ≡ cv (AD.Tan.TanO A) (BSem.⟦ (tan f) ᵀˢ ⟧ˡ x v)
ev-tanᵀˢ f a = ev-sem ((tan f) ᵀˢ) (okT-ᵀˢ (tan f) (okT-tan f a))
