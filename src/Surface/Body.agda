{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Scalar bodies in the surface syntax (Syntax.Term over Body): Agda
-- lambdas with + * - / exp log sqrt sin cos max and literals.
-- Float-only operations take the evidence True (isFloat s) as an
-- implicit (see Float).  Used by the tensor maps of Surface.Tensor.
------------------------------------------------------------------------

module Surface.Body where

open import Data.Bool.Base using () renaming (T to True)
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Signature.Arith as Ar using (S; isFloat)
open import Signature.Real as Re using (Body)
import Syntax.Free Body as BF
import Syntax.Term
module B = Syntax.Term Body

private
  variable
    s : Scalar
    Γ : B.Cx

infixl 6 _+_ _-_
infixl 7 _*_ _/_

_+_ _*_ : B.Tm Γ (S s) → B.Tm Γ (S s) → B.Tm Γ (S s)
x + y = B.op (inj₁ (Ar.add _)) (x B., y)
x * y = B.op (inj₁ (Ar.mul _)) (x B., y)

-- Float-only operations.  In closed code the evidence that s is a
-- float type is an implicit, solved by computation; in code generic in
-- s, open `Float s fl` with the evidence in hand.
module Float (s : Scalar) .(fl : True (isFloat s)) where
  infixl 6 _-_
  infixl 7 _/_

  _-_ _/_ max : B.Tm Γ (S s) → B.Tm Γ (S s) → B.Tm Γ (S s)
  x - y   = B.op (inj₂ (Re.sub s {fl})) (x B., y)
  x / y   = B.op (inj₂ (Re.div s {fl})) (x B., y)
  max x y = B.op (inj₂ (Re.max s {fl})) (x B., y)

  exp : B.Tm Γ (S s) → B.Tm Γ (S s)
  exp x = B.op (inj₂ (Re.exp s {fl})) x

  log : B.Tm Γ (S s) → B.Tm Γ (S s)
  log x = B.op (inj₂ (Re.log s {fl})) x

  sqrt sin cos : B.Tm Γ (S s) → B.Tm Γ (S s)
  sqrt x = B.op (inj₂ (Re.sqrt s {fl})) x
  sin x  = B.op (inj₂ (Re.sin s {fl})) x
  cos x  = B.op (inj₂ (Re.cos s {fl})) x

_-_ _/_ max : .{fl : True (isFloat s)} → B.Tm Γ (S s) → B.Tm Γ (S s) → B.Tm Γ (S s)
_-_ {fl = fl} = Float._-_ _ fl
_/_ {fl = fl} = Float._/_ _ fl
max {fl = fl} = Float.max _ fl

exp : .{fl : True (isFloat s)} → B.Tm Γ (S s) → B.Tm Γ (S s)
exp {fl = fl} = Float.exp _ fl

log : .{fl : True (isFloat s)} → B.Tm Γ (S s) → B.Tm Γ (S s)
log {fl = fl} = Float.log _ fl

sqrt sin cos : .{fl : True (isFloat s)} → B.Tm Γ (S s) → B.Tm Γ (S s)
sqrt {fl = fl} = Float.sqrt _ fl
sin {fl = fl}  = Float.sin _ fl
cos {fl = fl}  = Float.cos _ fl

lit : ∀ {s} → ℕ → B.Tm Γ (S s)
lit {s = s} n = B.op (inj₁ (Ar.const s n)) B.⟨⟩

-- Bodies of one, two and three arguments, as Agda lambdas.
Body₁ Body₂ Body₃ : Scalar → Set
Body₁ s = B.Var (B.ε B.▸ S s) (S s) → B.Tm (B.ε B.▸ S s) (S s)
Body₂ s = B.Var (B.ε B.▸ S s) (S s) → B.Var (B.ε B.▸ S s B.▸ S s) (S s) →
          B.Tm (B.ε B.▸ S s B.▸ S s) (S s)
Body₃ s = B.Var (B.ε B.▸ S s) (S s) → B.Var (B.ε B.▸ S s B.▸ S s) (S s) →
          B.Var (B.ε B.▸ S s B.▸ S s B.▸ S s) (S s) → B.Tm (B.ε B.▸ S s B.▸ S s B.▸ S s) (S s)

body₁ : Body₁ s → S s × 𝟙 BF.⇒ S s
body₁ k = B.fun₁ k BF.∘ BF.π₁

body₂ : Body₂ s → S s × (S s × 𝟙) BF.⇒ S s
body₂ k = B.fun₂ k BF.∘ BF.⟨ BF.π₁ , BF.π₁ BF.∘ BF.π₂ ⟩

body₃ : Body₃ s → S s × (S s × (S s × 𝟙)) BF.⇒ S s
body₃ k = B.fun₃ k BF.∘ BF.⟨ BF.π₁ , BF.⟨ BF.π₁ BF.∘ BF.π₂ , BF.π₁ BF.∘ BF.π₂ BF.∘ BF.π₂ ⟩ ⟩

