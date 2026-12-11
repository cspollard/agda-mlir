{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Surface syntax for tensor programs (Syntax.Term over Linalg).
--
--   softmax g = fun₁ λ x →
--     let′ m ≔ max[ g ] x ⨾
--     let′ e ≔ map₂ id g (λ a b → exp (a - b)) x m ⨾
--     map₂ id g (λ a t → a / t) e (sum[ g ] e)
--
-- Scalar bodies are terms too (Syntax.Term over Body), written as Agda
-- lambdas with + * - / exp max and literals.  Float-only operations
-- take their evidence ⦃ IsFloat s ⦄ by instance search.  Side
-- conditions of reductions are irrelevant implicit arguments, solved
-- automatically for closed index maps.
------------------------------------------------------------------------

module Surface.Linalg where

open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Linear.Index using (Prod; _⇒ⁱ_; idⁱ)
open import Signature.Arith as Ar using (S)
open import Signature.Real as Re using (Body; IsFloat; isFloat-true)
open import Signature.Linalg as La using (Linalg; Tsr; Args; Comb; sumᶜ; maxᶜ; validReduce)
import Syntax.Free Body as BF

open import Syntax.Term Linalg public
import Syntax.Term
module B = Syntax.Term Body

private
  variable
    s : Scalar
    Γ : B.Cx
    Δ : Cx
    Z S₁ S₂ S₃ T : Prod

------------------------------------------------------------------------
-- Scalar bodies

infixl 6 _+_ _-_
infixl 7 _*_ _/_

_+_ _*_ : B.Tm Γ (S s) → B.Tm Γ (S s) → B.Tm Γ (S s)
x + y = B.op (inj₁ (Ar.add _)) (x B., y)
x * y = B.op (inj₁ (Ar.mul _)) (x B., y)

_-_ _/_ max : ⦃ IsFloat s ⦄ → B.Tm Γ (S s) → B.Tm Γ (S s) → B.Tm Γ (S s)
_-_ ⦃ f ⦄ x y = B.op (inj₂ (Re.sub _ {isFloat-true f})) (x B., y)
_/_ ⦃ f ⦄ x y = B.op (inj₂ (Re.div _ {isFloat-true f})) (x B., y)
max ⦃ f ⦄ x y = B.op (inj₂ (Re.max _ {isFloat-true f})) (x B., y)

exp : ⦃ IsFloat s ⦄ → B.Tm Γ (S s) → B.Tm Γ (S s)
exp ⦃ f ⦄ x = B.op (inj₂ (Re.exp _ {isFloat-true f})) x

lit : ∀ {s} → ℕ → B.Tm Γ (S s)
lit {s = s} n = B.op (inj₁ (Ar.const s n)) B.⟨⟩

-- Bodies of one, two and three arguments, as Agda lambdas.
Body₁ Body₂ Body₃ : Scalar → Set
Body₁ s = B.Var (B.ε B.▸ S s) (S s) → B.Tm (B.ε B.▸ S s) (S s)
Body₂ s = B.Var (B.ε B.▸ S s B.▸ S s) (S s) → B.Var (B.ε B.▸ S s B.▸ S s) (S s) →
          B.Tm (B.ε B.▸ S s B.▸ S s) (S s)
Body₃ s = B.Var (B.ε B.▸ S s B.▸ S s B.▸ S s) (S s) → B.Var (B.ε B.▸ S s B.▸ S s B.▸ S s) (S s) →
          B.Var (B.ε B.▸ S s B.▸ S s B.▸ S s) (S s) → B.Tm (B.ε B.▸ S s B.▸ S s B.▸ S s) (S s)

body₁ : Body₁ s → S s × 𝟙 BF.⇒ S s
body₁ k = B.fun₁ k BF.∘ BF.π₁

body₂ : Body₂ s → S s × (S s × 𝟙) BF.⇒ S s
body₂ k = B.fun₂ k BF.∘ BF.⟨ BF.π₁ , BF.π₁ BF.∘ BF.π₂ ⟩

body₃ : Body₃ s → S s × (S s × (S s × 𝟙)) BF.⇒ S s
body₃ k = B.fun₃ k BF.∘ BF.⟨ BF.π₁ , BF.⟨ BF.π₁ BF.∘ BF.π₂ , BF.π₁ BF.∘ BF.π₂ BF.∘ BF.π₂ ⟩ ⟩

------------------------------------------------------------------------
-- Tensor operations

-- Pointwise maps over the iteration shape Z, each input read through
-- its index map (so broadcasting is an index map that drops axes).
map₁ : (f : Z ⇒ⁱ S₁) → Body₁ s → Tm Δ (Tsr S₁ s) → Tm Δ (Tsr Z s)
map₁ f k x = op (La.map _ (f La.∷ La.[]) (body₁ k)) (x , ⟨⟩)

map₂ : (f₁ : Z ⇒ⁱ S₁) (f₂ : Z ⇒ⁱ S₂) → Body₂ s →
       Tm Δ (Tsr S₁ s) → Tm Δ (Tsr S₂ s) → Tm Δ (Tsr Z s)
map₂ f₁ f₂ k x y = op (La.map _ (f₁ La.∷ f₂ La.∷ La.[]) (body₂ k)) (x , y , ⟨⟩)

map₃ : (f₁ : Z ⇒ⁱ S₁) (f₂ : Z ⇒ⁱ S₂) (f₃ : Z ⇒ⁱ S₃) → Body₃ s →
       Tm Δ (Tsr S₁ s) → Tm Δ (Tsr S₂ s) → Tm Δ (Tsr S₃ s) → Tm Δ (Tsr Z s)
map₃ f₁ f₂ f₃ k x y z =
  op (La.map _ (f₁ La.∷ f₂ La.∷ f₃ La.∷ La.[]) (body₃ k)) (x , y , z , ⟨⟩)

-- Reductions over the fibres of g.
sum[_] : (g : Z ⇒ⁱ T) → .{True (validReduce s sumᶜ g)} → Tm Δ (Tsr Z s) → Tm Δ (Tsr T s)
sum[ g ] {v} x = op (La.reduce _ sumᶜ g {v}) x

max[_] : (g : Z ⇒ⁱ T) → .{True (validReduce s maxᶜ g)} → Tm Δ (Tsr Z s) → Tm Δ (Tsr T s)
max[ g ] {v} x = op (La.reduce _ maxᶜ g {v}) x

-- The identity index map, for an input read at the iteration point.
id′ : Z ⇒ⁱ Z
id′ = idⁱ _
