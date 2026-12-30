{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Tensor operations in the surface syntax, over any signature Σ that
-- contains Linalg: inj embeds a generator, lift a Linalg program (for
-- the operations defined as composites, such as maxPool2d).
-- Surface.Linalg instantiates it at Linalg itself (inj and lift the
-- identity), Surface.Full at the full signature Signature.Full.Σ, so
-- tensor code can be written inside effectful programs.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)
open import Signature.Linalg using (Linalg)
import Syntax.Free

module Surface.Tensor (Σ : Sig)
  (inj  : ∀ {A B} → Linalg A B → Σ A B)
  (lift : ∀ {A B} → Syntax.Free._⇒_ Linalg A B → Syntax.Free._⇒_ Σ A B) where

open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; suc)
open import Data.String.Base using (String)

open import Syntax.Ty
open import Linear.Index using (Prod; _⇒ⁱ_; ι; _⊗_)
open import Linear.Index.Affine using (_⇒ᵃ_; idᵃ)
open import Signature.Arith as Ar using (S; isFloat)
open import Signature.Linalg as La using (Tsr; sumᶜ; maxᶜ; validReduce)
open import Signature.Linalg.Einsum using (outShapeOf)
open import Signature.Linalg.Einsum as E using (Ok)
open import Signature.Linalg.Einsum using (Okˢ)
open import Linear.Einsum.Spec using (Sizes; inShapes; outShape)
import Signature.Linalg.Named as N
open import Signature.Linalg.Conv as C using (Ext; Out₄)

open import Syntax.Term Σ
open import Surface.Body using (Body₁; Body₂; Body₃; body₁; body₂; body₃)

private
  variable
    s : Scalar
    Δ : Cx
    Z S₁ S₂ S₃ T : Prod

-- Pointwise maps over the iteration shape Z, each input read through
-- its index map (so broadcasting is an index map that drops axes).
map₁ : (f : Z ⇒ᵃ S₁) → Body₁ s → Tm Δ (Tsr S₁ s) → Tm Δ (Tsr Z s)
map₁ f k x = op (inj (La.map _ (f La.∷ La.[]) (body₁ k))) (x , ⟨⟩)

map₂ : (f₁ : Z ⇒ᵃ S₁) (f₂ : Z ⇒ᵃ S₂) → Body₂ s →
       Tm Δ (Tsr S₁ s) → Tm Δ (Tsr S₂ s) → Tm Δ (Tsr Z s)
map₂ f₁ f₂ k x y = op (inj (La.map _ (f₁ La.∷ f₂ La.∷ La.[]) (body₂ k))) (x , y , ⟨⟩)

map₃ : (f₁ : Z ⇒ᵃ S₁) (f₂ : Z ⇒ᵃ S₂) (f₃ : Z ⇒ᵃ S₃) → Body₃ s →
       Tm Δ (Tsr S₁ s) → Tm Δ (Tsr S₂ s) → Tm Δ (Tsr S₃ s) → Tm Δ (Tsr Z s)
map₃ f₁ f₂ f₃ k x y z =
  op (inj (La.map _ (f₁ La.∷ f₂ La.∷ f₃ La.∷ La.[]) (body₃ k))) (x , y , z , ⟨⟩)

-- Reductions over the fibres of g.
sum[_] : (g : Z ⇒ⁱ T) → .{True (validReduce s sumᶜ g)} → Tm Δ (Tsr Z s) → Tm Δ (Tsr T s)
sum[ g ] {v} x = op (inj (La.reduce _ sumᶜ g {v})) x

max[_] : (g : Z ⇒ⁱ T) → .{True (validReduce s maxᶜ g)} → Tm Δ (Tsr Z s) → Tm Δ (Tsr T s)
max[ g ] {v} x = op (inj (La.reduce _ maxᶜ g {v})) x

-- Min reduction derived via -max(-x): inherits verified AD, fusion and derivatives.
min[_] : .{fl : True (isFloat s)} (g : Z ⇒ⁱ T) → .{True (validReduce s maxᶜ g)} →
         Tm Δ (Tsr Z s) → Tm Δ (Tsr T s)
min[_] {fl = fl} g {v} x =
  map₁ (idᵃ _) (λ a → Surface.Body.lit 0 - a) (max[ g ] {v} (map₁ (idᵃ _) (λ a → Surface.Body.lit 0 - a) x))
  where open Surface.Body.Float _ fl using (_-_)

-- The identity index map, for an input read at the iteration point.
id′ : Z ⇒ᵃ Z
id′ = idᵃ _

-- Einsum by named axes: einsum₂ "ij,jk->ik" x y is one generic
-- (Signature.Linalg.Einsum).  The spec is checked against the shapes
-- by computation.
einsum₁ : (spec : String) → .{True (Ok s spec (S₁ ∷ []))} →
          Tm Δ (Tsr S₁ s) → Tm Δ (Tsr (outShapeOf spec (S₁ ∷ [])) s)
einsum₁ {s = s} {S₁ = S₁} spec {ok} x = op (inj (E.einsum s spec (S₁ ∷ []) {ok})) (x , ⟨⟩)

einsum₂ : (spec : String) → .{True (Ok s spec (S₁ ∷ S₂ ∷ []))} →
          Tm Δ (Tsr S₁ s) → Tm Δ (Tsr S₂ s) → Tm Δ (Tsr (outShapeOf spec (S₁ ∷ S₂ ∷ [])) s)
einsum₂ {s = s} {S₁ = S₁} {S₂ = S₂} spec {ok} x y = op (inj (E.einsum s spec (S₁ ∷ S₂ ∷ []) {ok})) (x , y , ⟨⟩)

einsum₃ : (spec : String) → .{True (Ok s spec (S₁ ∷ S₂ ∷ S₃ ∷ []))} →
          Tm Δ (Tsr S₁ s) → Tm Δ (Tsr S₂ s) → Tm Δ (Tsr S₃ s) →
          Tm Δ (Tsr (outShapeOf spec (S₁ ∷ S₂ ∷ S₃ ∷ [])) s)
einsum₃ {s = s} {S₁ = S₁} {S₂ = S₂} {S₃ = S₃} spec {ok} x y z =
  op (inj (E.einsum s spec (S₁ ∷ S₂ ∷ S₃ ∷ []) {ok})) (x , y , z , ⟨⟩)

-- Einsum with the size of each letter given, for code generic in the
-- sizes (where the shapes are not closed): the operands as one tuple,
--   einsumˢ "bhwc,hwck->bk" env (x , w , ⟨⟩).
einsumˢ : (spec : String) (env : Sizes) → .{ok : True (Okˢ s spec env)} →
          Tm Δ (La.Ins (inShapes spec env) s) → Tm Δ (Tsr (outShape spec env) s)
einsumˢ {s = s} spec env {ok} xs = op (inj (E.einsumˢ s spec env {ok})) xs

------------------------------------------------------------------------
-- Network building blocks

-- The named matmul (Signature.Linalg.Named): x (m × n), y (n × p).
matmul : ∀ {m n p} → Tm Δ (Tsr (ι m ⊗ ι n) s) → Tm Δ (Tsr (ι n ⊗ ι p) s) → Tm Δ (Tsr (ι m ⊗ ι p) s)
matmul {s = s} {m = m} {n} {p} x y = op (inj (N.matmul s m n p)) (x , y , ⟨⟩)

-- Convolution with strides sh, sw: input n × H × W × c, kernel
-- kh × kw × c × f (Signature.Linalg.Conv).
conv2d : ∀ (sh sw : ℕ) {n oh ow kh kw c f} →
         Tm Δ (Tsr (ι n ⊗ ι (Ext sh oh kh) ⊗ ι (Ext sw ow kw) ⊗ ι c) s) →
         Tm Δ (Tsr (ι (suc kh) ⊗ ι (suc kw) ⊗ ι c ⊗ ι f) s) →
         Tm Δ (Tsr (Out₄ n oh ow f) s)
conv2d {s = s} sh sw {n} {oh} {ow} {kh} {kw} {c} {f} x k =
  op (inj (C.conv2d s sh sw {n} {oh} {ow} {kh} {kw} {c} {f})) (x , k , ⟨⟩)

-- Max pooling over (suc kh) × (suc kw) windows, strides sh, sw.
maxPool2d : .{fl : True (isFloat s)} (sh sw : ℕ) {n oh ow kh kw c : ℕ} →
            Tm Δ (Tsr (ι n ⊗ ι (Ext sh oh kh) ⊗ ι (Ext sw ow kw) ⊗ ι c) s) →
            Tm Δ (Tsr (Out₄ n oh ow c) s)
maxPool2d {s = s} {fl = fl} sh sw {n} {oh} {ow} {kh} {kw} {c} x =
  call (lift (C.maxPool2d s fl sh sw {n} {oh} {ow} {kh} {kw} {c})) x
