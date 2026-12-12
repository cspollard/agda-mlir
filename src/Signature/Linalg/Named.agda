{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Named linear-algebra ops, defined as einsums and proven to compute
-- what their names say, for all sizes.
--
-- The general fact (einsum-sum): an entry of an einsum is the sum,
-- over the reduced letters, of the product of the operands read at
-- (output letters, reduced letters).  Each named op is then an
-- instance, by computation; matmul is composition in Lin.  Over any
-- semiring of scalars.
------------------------------------------------------------------------

module Signature.Linalg.Named where

open import Algebra.Bundles using (Semiring)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Level using (lift)

open import Syntax.Ty
open import Linear.Index using (Prod; 𝟏; ι; _⊗_; ⌜_⌝; P)
import Linear.Shape as Sh
import Linear.Einsum.Spec as Spec
open Spec using (Sizes; inShapes; outShape; redShape)
open import Signature.Linalg using (Linalg; Ins; Tsr; module Reference)
open import Signature.Linalg.Einsum using (einsumˢ; planOf; toMaps; prodBody)
open import Signature.Real using (RealOps)

------------------------------------------------------------------------
-- The ops

private
  e₂ : ℕ → ℕ → Sizes
  e₂ m n = ('i' , m) ∷ ('j' , n) ∷ []

  e₃ : ℕ → ℕ → ℕ → Sizes
  e₃ m n p = ('i' , m) ∷ ('j' , n) ∷ ('k' , p) ∷ []

matmul : ∀ s m n p → Linalg (Ins (ι m ⊗ ι n ∷ ι n ⊗ ι p ∷ []) s) (Tsr (ι m ⊗ ι p) s)
matmul s m n p = einsumˢ s "ij,jk->ik" (e₃ m n p)

matvec : ∀ s m n → Linalg (Ins (ι m ⊗ ι n ∷ ι n ∷ []) s) (Tsr (ι m) s)
matvec s m n = einsumˢ s "ij,j->i" (e₂ m n)

transpose : ∀ s m n → Linalg (Ins (ι m ⊗ ι n ∷ []) s) (Tsr (ι n ⊗ ι m) s)
transpose s m n = einsumˢ s "ij->ji" (e₂ m n)

dot : ∀ s n → Linalg (Ins (ι n ∷ ι n ∷ []) s) (Tsr 𝟏 s)
dot s n = einsumˢ s "i,i->" (('i' , n) ∷ [])

outer : ∀ s m n → Linalg (Ins (ι m ∷ ι n ∷ []) s) (Tsr (ι m ⊗ ι n) s)
outer s m n = einsumˢ s "i,j->ij" (e₂ m n)

trace : ∀ s n → Linalg (Ins (ι n ⊗ ι n ∷ []) s) (Tsr 𝟏 s)
trace s n = einsumˢ s "ii->" (('i' , n) ∷ [])

------------------------------------------------------------------------
-- What they compute

module Laws {c ℓ} (Rs : Scalar → Semiring c ℓ) (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) where
  open Reference (λ s → Semiring.rawSemiring (Rs s)) ops
  import Linear.Einsum
  import Linear.Lin
  open import Linear.Sum.Base using (∑)

  private
    module S s = Semiring (Rs s)
    ∑ˢ : ∀ s (U : Sh.Shape) → (Sh.Pos U → S.Carrier s) → S.Carrier s
    ∑ˢ s = ∑ (S.rawSemiring s)

  -- The general fact.
  einsum-sum : ∀ s spec env .ok xs t →
    S._≈_ s (⟦ einsumˢ s spec env {ok} ⟧ᴳ xs t)
            (∑ˢ s ⌜ redShape spec env ⌝ (λ r →
               Ar.⟦ prodBody s (inShapes spec env) ⟧ (gatherAll (toMaps (planOf s spec env ok)) xs (t , r))))
  einsum-sum s spec env ok xs t =
    Linear.Einsum.scatter-π₁ (Rs s) (outShape spec env) (redShape spec env) _ t

  matmul-entry : ∀ s m n p x y i k →
    S._≈_ s (⟦ matmul s m n p ⟧ᴳ (x , y , lift tt) (i , k))
            (∑ˢ s (Sh.ι n) (λ j → S._*_ s (x (i , j)) (y (j , k))))
  matmul-entry s m n p x y i k = einsum-sum s "ij,jk->ik" (e₃ m n p) tt (x , y , lift tt) (i , k)

  -- Matmul is composition in Lin (matrices stored as codomain ⊗ domain).
  matmul-∘ : ∀ s m n p (N : Linear.Lin.Mat (Rs s) (Sh.ι n) (Sh.ι m)) (M : Linear.Lin.Mat (Rs s) (Sh.ι p) (Sh.ι n)) i k →
    S._≈_ s (⟦ matmul s m n p ⟧ᴳ ((λ { (a , b) → N a b }) , (λ { (a , b) → M a b }) , lift tt) (i , k))
            (Linear.Lin._∘M_ (Rs s) N M i k)
  matmul-∘ s m n p N M i k = matmul-entry s m n p _ _ i k

  matvec-entry : ∀ s m n A v i →
    S._≈_ s (⟦ matvec s m n ⟧ᴳ (A , v , lift tt) i) (∑ˢ s (Sh.ι n) (λ j → S._*_ s (A (i , j)) (v j)))
  matvec-entry s m n A v i = einsum-sum s "ij,j->i" (e₂ m n) tt (A , v , lift tt) i

  transpose-entry : ∀ s m n x i j →
    S._≈_ s (⟦ transpose s m n ⟧ᴳ (x , lift tt) (j , i)) (x (i , j))
  transpose-entry s m n x i j = einsum-sum s "ij->ji" (e₂ m n) tt (x , lift tt) (j , i)

  dot-entry : ∀ s n x y →
    S._≈_ s (⟦ dot s n ⟧ᴳ (x , y , lift tt) tt) (∑ˢ s (Sh.ι n) (λ i → S._*_ s (x i) (y i)))
  dot-entry s n x y = einsum-sum s "i,i->" (('i' , n) ∷ []) tt (x , y , lift tt) tt

  outer-entry : ∀ s m n x y i j →
    S._≈_ s (⟦ outer s m n ⟧ᴳ (x , y , lift tt) (i , j)) (S._*_ s (x i) (y j))
  outer-entry s m n x y i j = einsum-sum s "i,j->ij" (e₂ m n) tt (x , y , lift tt) (i , j)

  trace-entry : ∀ s n A →
    S._≈_ s (⟦ trace s n ⟧ᴳ (A , lift tt) tt) (∑ˢ s (Sh.ι n) (λ i → A (i , i)))
  trace-entry s n A = einsum-sum s "ii->" (('i' , n) ∷ []) tt (A , lift tt) tt
