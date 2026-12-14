{-# OPTIONS --without-K --safe #-}

-- Spike 0c: forward mode over scalar Body through Σ_Body L, and the
-- agreement of the bundle functor D with  E ∘ D⃗  (semantically, up to
-- zip).  Tan (scalar s) = ⌈ scalar s ⌉ for every s (integer tangents
-- as today); the refinement Tan int = 𝟘 is not done here.
open import Algebra.Bundles.Raw using (RawSemiring)
open import Syntax.Ty
open import Signature.Real using (Body; RealOps)
import Syntax.Free Body as FB

module BodyL {c ℓ} (R : Scalar → RawSemiring c ℓ) (ops : RealOps R)
  -- Tensors do not occur in Body: their zero is the tensor signature's
  -- (Stage 4); here a parameter, never evaluated below.
  (zeroTen : ∀ P s → 𝟙 FB.⇒ ‵ tensor P s) where

open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym)
open import Data.Bool.Base using (T)

open import Signature.Arith using (S; add; mul; const; isFloat)
open import Signature.Real using (sub; div; max; ge; exp; log; sqrt; sin; cos; xori; shrui; shli; remui; uitofp)
open import Syntax.Free Body as F hiding (Δ)
import AD.Forward Body Body as Fwd
open import AD.Forward.Body.Syntax using (Dᴳ)
open import LObj

data ΛB : Obj → LObj Ty → LObj Ty → Set where
  mulL mulR : ∀ s → ΛB (S s) ⌈ scalar s ⌉ ⌈ scalar s ⌉
  divR      : ∀ s .{fl : T (isFloat s)} → ΛB (S s) ⌈ scalar s ⌉ ⌈ scalar s ⌉
  negl      : ∀ s .{fl : T (isFloat s)} → ΛB 𝟙 ⌈ scalar s ⌉ ⌈ scalar s ⌉
  subl      : ∀ s .{fl : T (isFloat s)} → ΛB 𝟙 (⌈ scalar s ⌉ ⊕ ⌈ scalar s ⌉) ⌈ scalar s ⌉

open import SigmaL Body Ty ΛB ⌈_⌉ public
open import Lin Body Ty ΛB public

lobj : LObj Ty → Obj
lobj 𝟘         = 𝟙
lobj ⌈ t ⌉     = ‵ t
lobj (X ⊕ Y)   = lobj X × lobj Y

private
  b₀ : ∀ s {A} → A ⇒ S s
  b₀ s = gen (inj₁ (const s 0)) ∘ !

  addB : ∀ s → S s × S s ⇒ S s
  addB s = gen (inj₁ (add s))

zeroO : ∀ Y {A} → A ⇒ lobj Y
zeroO 𝟘                 = !
zeroO ⌈ scalar s ⌉      = b₀ s
zeroO ⌈ tensor P s ⌉    = zeroTen P s ∘ !
zeroO (X ⊕ Y)           = ⟨ zeroO X , zeroO Y ⟩

-- Sum on lobj Y: only scalars (and zero objects) are needed here.
-- Tensors: parameter-free stand-in is the left argument (unused).
plusO : ∀ Y → lobj Y × lobj Y ⇒ lobj Y
plusO 𝟘                 = !
plusO ⌈ scalar s ⌉      = addB s
plusO ⌈ tensor P s ⌉    = π₁
plusO (X ⊕ Y)           = ⟨ plusO X ∘ ⟨ π₁ ∘ π₁ , π₁ ∘ π₂ ⟩ , plusO Y ∘ ⟨ π₂ ∘ π₁ , π₂ ∘ π₂ ⟩ ⟩

evΛ : ∀ {P X Y Γ} → ΛB P X Y → Γ ⇒ P → Γ × lobj X ⇒ lobj Y
evΛ (mulL s)    p = gen (inj₁ (mul s)) ∘ ⟨ p ∘ π₁ , π₂ ⟩
evΛ (mulR s)    p = gen (inj₁ (mul s)) ∘ ⟨ π₂ , p ∘ π₁ ⟩
evΛ (divR s {fl}) p = gen (inj₂ (div s {fl})) ∘ ⟨ π₂ , p ∘ π₁ ⟩
evΛ (negl s {fl}) p = gen (inj₂ (sub s {fl})) ∘ ⟨ b₀ s , π₂ ⟩
evΛ (subl s {fl}) p = gen (inj₂ (sub s {fl})) ∘ ⟨ π₁ ∘ π₂ , π₂ ∘ π₂ ⟩

ev : ∀ {Γ X Y} → Lin Γ X Y → Γ × lobj X ⇒ lobj Y
ev idˡ           = π₂
ev (g ∘ˡ f)      = ev g ∘ ⟨ π₁ , ev f ⟩
ev 0ˡ            = zeroO _ ∘ !
ev (f +ˡ g)      = plusO _ ∘ ⟨ ev f , ev g ⟩
ev π₁ˡ           = π₁ ∘ π₂
ev π₂ˡ           = π₂ ∘ π₂
ev ⟨ f , g ⟩ˡ    = ⟨ ev f , ev g ⟩
ev [ f , g ]ˡ    = plusO _ ∘ ⟨ ev f ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩ , ev g ∘ ⟨ π₁ , π₂ ∘ π₂ ⟩ ⟩
ev (lgen l p)    = evΛ l p

-- The linear derivative of each generator (primal parameters read
-- from the generator's own input, coordinates π₁, π₂).
private
  x₂ y₂ : ∀ {s} → S s × S s ⇒ S s
  x₂ = π₁
  y₂ = π₂
  gB : ∀ s .{fl : T (isFloat s)} → S s × S s ⇒ S s
  gB s {fl} = gen (inj₂ (ge s {fl})) ∘ ⟨ π₁ , π₂ ⟩

Dᴸ : ∀ {A B} → Body A B → Lin A (Tan A) (Tan B)
Dᴸ (inj₁ (add s))     = π₁ˡ +ˡ π₂ˡ
Dᴸ (inj₁ (mul s))     = lgen (mulR s) y₂ ∘ˡ π₁ˡ +ˡ lgen (mulL s) x₂ ∘ˡ π₂ˡ
Dᴸ (inj₁ (const s n)) = 0ˡ
Dᴸ (inj₂ (sub s {fl})) = lgen (subl s {fl}) !
Dᴸ (inj₂ (div s {fl})) =
  lgen (subl s {fl}) ! ∘ˡ ⟨ lgen (divR s {fl}) y₂ ∘ˡ π₁ˡ
                          , lgen (mulL s) (gen (inj₂ (div s {fl})) ∘ ⟨ x₂ , y₂ ⟩)
                            ∘ˡ (lgen (divR s {fl}) y₂ ∘ˡ π₂ˡ) ⟩ˡ
Dᴸ (inj₂ (max s {fl})) =
  lgen (mulL s) (gB s {fl}) ∘ˡ π₁ˡ +ˡ lgen (subl s {fl}) ! ∘ˡ ⟨ π₂ˡ , lgen (mulL s) (gB s {fl}) ∘ˡ π₂ˡ ⟩ˡ
Dᴸ (inj₂ (ge s))      = 0ˡ
Dᴸ (inj₂ (exp s {fl})) = lgen (mulL s) (gen (inj₂ (exp s {fl})))
Dᴸ (inj₂ (log s {fl})) = lgen (divR s {fl}) id
Dᴸ (inj₂ (sqrt s {fl})) = lgen (divR s {fl}) (gen (inj₁ (add s)) ∘ ⟨ r , r ⟩)
  where r = gen (inj₂ (sqrt s {fl}))
Dᴸ (inj₂ (sin s {fl})) = lgen (mulL s) (gen (inj₂ (cos s {fl})))
Dᴸ (inj₂ (cos s {fl})) = lgen (negl s {fl}) ! ∘ˡ lgen (mulL s) (gen (inj₂ (sin s {fl})))
Dᴸ (inj₂ (xori s))    = 0ˡ
Dᴸ (inj₂ (shrui s))   = 0ˡ
Dᴸ (inj₂ (shli s))    = 0ˡ
Dᴸ (inj₂ (remui s))   = 0ˡ
Dᴸ (inj₂ (uitofp s t)) = 0ˡ

-- D⃗ on the second component, by recursion on the syntax (the unique
-- cartesian extension of Dᴸ; the first component of D⃗ f is f).
tan : ∀ {A B} → A ⇒ B → Lin A (Tan A) (Tan B)
tan id          = idˡ
tan (g ∘ f)     = reindex f (tan g) ∘ˡ tan f
tan (gen σ)     = Dᴸ σ
tan !           = 0ˡ
tan π₁          = π₁ˡ
tan π₂          = π₂ˡ
tan ⟨ f , g ⟩   = ⟨ tan f , tan g ⟩ˡ
