{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Surface syntax for tensor programs (Syntax.Term over Linalg).
--
--   softmax g = fun₁ λ x →
--     let′ m ≔ max[ g ] x ⨾
--     let′ e ≔ map₂ id g (λ a b → exp (a - b)) x m ⨾
--     map₂ id g (λ a t → a / t) e (sum[ g ] e)
--
-- Networks use matmul, conv2d, maxPool2d and einsumˢ (sizes generic):
--
--   dense x p = map₂ id′ (fromⁱ π₂ⁱ) (λ a c → a + c) (matmul x (fst p)) (snd p)
--
-- Scalar bodies are terms too (Syntax.Term over Body), written as Agda
-- lambdas with + * - / exp log sqrt sin cos max and literals.  Float-only operations
-- take the evidence True (isFloat s) as an implicit (see Float).  Side
-- conditions of reductions are irrelevant implicit arguments, solved
-- automatically for closed index maps.
------------------------------------------------------------------------

module Surface.Linalg where

open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Sum.Base using (inj₁; inj₂)

open import Syntax.Ty
open import Linear.Index using (Prod; _⇒ⁱ_; ι; _⊗_)
open import Linear.Index.Affine using (_⇒ᵃ_; idᵃ)
open import Signature.Arith as Ar using (S; isFloat)
open import Signature.Real as Re using (Body)
open import Signature.Linalg as La using (Linalg; Tsr; Args; Comb; sumᶜ; maxᶜ; validReduce)
import Syntax.Free Body as BF
open import Data.String.Base using (String)
open import Signature.Linalg.Einsum using (outShapeOf)
open import Signature.Linalg.Einsum as E using (Ok)
open import Signature.Linalg.Einsum using (Okˢ)
open import Linear.Einsum.Spec using (Sizes; inShapes; outShape)
import Signature.Linalg.Named as N
open import Signature.Linalg.Conv as C using (Ext; Out₄)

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

------------------------------------------------------------------------
-- Tensor operations

-- Pointwise maps over the iteration shape Z, each input read through
-- its index map (so broadcasting is an index map that drops axes).
map₁ : (f : Z ⇒ᵃ S₁) → Body₁ s → Tm Δ (Tsr S₁ s) → Tm Δ (Tsr Z s)
map₁ f k x = op (La.map _ (f La.∷ La.[]) (body₁ k)) (x , ⟨⟩)

map₂ : (f₁ : Z ⇒ᵃ S₁) (f₂ : Z ⇒ᵃ S₂) → Body₂ s →
       Tm Δ (Tsr S₁ s) → Tm Δ (Tsr S₂ s) → Tm Δ (Tsr Z s)
map₂ f₁ f₂ k x y = op (La.map _ (f₁ La.∷ f₂ La.∷ La.[]) (body₂ k)) (x , y , ⟨⟩)

map₃ : (f₁ : Z ⇒ᵃ S₁) (f₂ : Z ⇒ᵃ S₂) (f₃ : Z ⇒ᵃ S₃) → Body₃ s →
       Tm Δ (Tsr S₁ s) → Tm Δ (Tsr S₂ s) → Tm Δ (Tsr S₃ s) → Tm Δ (Tsr Z s)
map₃ f₁ f₂ f₃ k x y z =
  op (La.map _ (f₁ La.∷ f₂ La.∷ f₃ La.∷ La.[]) (body₃ k)) (x , y , z , ⟨⟩)

-- Reductions over the fibres of g.
sum[_] : (g : Z ⇒ⁱ T) → .{True (validReduce s sumᶜ g)} → Tm Δ (Tsr Z s) → Tm Δ (Tsr T s)
sum[ g ] {v} x = op (La.reduce _ sumᶜ g {v}) x

max[_] : (g : Z ⇒ⁱ T) → .{True (validReduce s maxᶜ g)} → Tm Δ (Tsr Z s) → Tm Δ (Tsr T s)
max[ g ] {v} x = op (La.reduce _ maxᶜ g {v}) x

-- The identity index map, for an input read at the iteration point.
id′ : Z ⇒ᵃ Z
id′ = idᵃ _

-- Einsum by named axes: einsum₂ "ij,jk->ik" x y is one generic
-- (Signature.Linalg.Einsum).  The spec is checked against the shapes
-- by computation.
einsum₁ : (spec : String) → .{True (Ok s spec (S₁ ∷ []))} →
          Tm Δ (Tsr S₁ s) → Tm Δ (Tsr (outShapeOf spec (S₁ ∷ [])) s)
einsum₁ {s = s} {S₁ = S₁} spec {ok} x = op (E.einsum s spec (S₁ ∷ []) {ok}) (x , ⟨⟩)

einsum₂ : (spec : String) → .{True (Ok s spec (S₁ ∷ S₂ ∷ []))} →
          Tm Δ (Tsr S₁ s) → Tm Δ (Tsr S₂ s) → Tm Δ (Tsr (outShapeOf spec (S₁ ∷ S₂ ∷ [])) s)
einsum₂ {s = s} {S₁ = S₁} {S₂ = S₂} spec {ok} x y = op (E.einsum s spec (S₁ ∷ S₂ ∷ []) {ok}) (x , y , ⟨⟩)

einsum₃ : (spec : String) → .{True (Ok s spec (S₁ ∷ S₂ ∷ S₃ ∷ []))} →
          Tm Δ (Tsr S₁ s) → Tm Δ (Tsr S₂ s) → Tm Δ (Tsr S₃ s) →
          Tm Δ (Tsr (outShapeOf spec (S₁ ∷ S₂ ∷ S₃ ∷ [])) s)
einsum₃ {s = s} {S₁ = S₁} {S₂ = S₂} {S₃ = S₃} spec {ok} x y z =
  op (E.einsum s spec (S₁ ∷ S₂ ∷ S₃ ∷ []) {ok}) (x , y , z , ⟨⟩)

-- Einsum with the size of each letter given, for code generic in the
-- sizes (where the shapes are not closed): the operands as one tuple,
--   einsumˢ "bhwc,hwck->bk" env (x , w , ⟨⟩).
einsumˢ : (spec : String) (env : Sizes) → .{ok : True (Okˢ s spec env)} →
          Tm Δ (La.Ins (inShapes spec env) s) → Tm Δ (Tsr (outShape spec env) s)
einsumˢ {s = s} spec env {ok} xs = op (E.einsumˢ s spec env {ok}) xs

------------------------------------------------------------------------
-- Network building blocks

-- The named matmul (Signature.Linalg.Named): x (m × n), y (n × p).
matmul : ∀ {m n p} → Tm Δ (Tsr (ι m ⊗ ι n) s) → Tm Δ (Tsr (ι n ⊗ ι p) s) → Tm Δ (Tsr (ι m ⊗ ι p) s)
matmul {s = s} {m = m} {n} {p} x y = op (N.matmul s m n p) (x , y , ⟨⟩)

-- Convolution with strides sh, sw: input n × H × W × c, kernel
-- kh × kw × c × f (Signature.Linalg.Conv).
conv2d : ∀ (sh sw : ℕ) {n oh ow kh kw c f} →
         Tm Δ (Tsr (ι n ⊗ ι (Ext sh oh kh) ⊗ ι (Ext sw ow kw) ⊗ ι c) s) →
         Tm Δ (Tsr (ι (suc kh) ⊗ ι (suc kw) ⊗ ι c ⊗ ι f) s) →
         Tm Δ (Tsr (Out₄ n oh ow f) s)
conv2d {s = s} sh sw {n} {oh} {ow} {kh} {kw} {c} {f} x k =
  op (C.conv2d s sh sw {n} {oh} {ow} {kh} {kw} {c} {f}) (x , k , ⟨⟩)

-- Max pooling over (suc kh) × (suc kw) windows, strides sh, sw.
maxPool2d : .{fl : True (isFloat s)} (sh sw : ℕ) {n oh ow kh kw c : ℕ} →
            Tm Δ (Tsr (ι n ⊗ ι (Ext sh oh kh) ⊗ ι (Ext sw ow kw) ⊗ ι c) s) →
            Tm Δ (Tsr (Out₄ n oh ow c) s)
maxPool2d {s = s} {fl = fl} sh sw {n} {oh} {ow} {kh} {kw} {c} x =
  call (C.maxPool2d s fl sh sw {n} {oh} {ow} {kh} {kw} {c}) x
