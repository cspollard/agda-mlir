{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Multilayer perceptrons, as morphisms of 𝓕 Linalg, for any sizes.
--
--   dense : x (batch × in), W (in × out), b (out)  ↦  x W + b
--   relu  : pointwise max(x, 0)
--   mlp₂  : dense₂ ∘ relu ∘ dense₁   (logits)
--
-- `dense` is a named matmul (Signature.Linalg.Named) followed by a map
-- broadcasting the bias along the batch (index map π₂ⁱ).  Laws:
-- dense-entry gives each entry as  b k + Σ_j x(i,j) W(j,k)  in any
-- semiring (from matmul-entry).
------------------------------------------------------------------------

module NN.MLP where

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Level using (lift)

open import Syntax.Ty
open import Linear.Index using (ι; _⊗_; π₂ⁱ)
open import Linear.Index.Affine using (idᵃ; fromⁱ)
open import Signature.Arith using (S; isFloat; add; const)
open import Signature.Real using (Body; RealOps)
import Signature.Real as Re
open import Signature.Linalg
import Signature.Linalg.Named as N
import Syntax.Free Body as B
import Syntax.Free Linalg as F
open F using (_⇒_)

-- A batch of b rows of n features.
Batch : ℕ → ℕ → Scalar → Obj
Batch b n s = Tsr (ι b ⊗ ι n) s

module _ (s : Scalar) where

  add₂ : S s × (S s × 𝟙) B.⇒ S s
  add₂ = B.gen (inj₁ (add s)) B.∘ B.⟨ B.π₁ , B.π₁ B.∘ B.π₂ ⟩

  -- x W + b, the bias broadcast along the batch.
  dense : ∀ b n m → Batch b n s × (Tsr (ι n ⊗ ι m) s × Tsr (ι m) s) ⇒ Batch b m s
  dense b n m =
    F.gen (map s (idᵃ _ ∷ fromⁱ π₂ⁱ ∷ []) add₂)
    F.∘ F.⟨ F.gen (N.matmul s b n m) F.∘ F.⟨ F.π₁ , F.⟨ F.π₁ F.∘ F.π₂ , F.! ⟩ ⟩
          , F.⟨ F.π₂ F.∘ F.π₂ , F.! ⟩ ⟩

module _ (s : Scalar) .(fl : True (isFloat s)) where

  reluB : S s × 𝟙 B.⇒ S s
  reluB = B.gen (inj₂ (Re.max s {fl})) B.∘ B.⟨ B.π₁ , B.gen (inj₁ (const s 0)) B.∘ B.! ⟩

  relu : ∀ {Z} → Tsr Z s ⇒ Tsr Z s
  relu {Z} = F.gen (map s (idᵃ Z ∷ []) reluB) F.∘ F.⟨ F.id , F.! ⟩

  -- Parameters of a two-layer MLP n → h → m.
  Params₂ : ℕ → ℕ → ℕ → Obj
  Params₂ n h m = (Tsr (ι n ⊗ ι h) s × Tsr (ι h) s) × (Tsr (ι h ⊗ ι m) s × Tsr (ι m) s)

  -- Logits of a batch.
  mlp₂ : ∀ b n h m → Batch b n s × Params₂ n h m ⇒ Batch b m s
  mlp₂ b n h m =
    dense s b h m F.∘ F.⟨ relu F.∘ dense s b n h F.∘ F.⟨ F.π₁ , F.π₁ F.∘ F.π₂ ⟩ , F.π₂ F.∘ F.π₂ ⟩

------------------------------------------------------------------------
-- Laws

module Laws {c ℓ} (Rs : Scalar → Semiring c ℓ) (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) where
  open Reference (λ s → Semiring.rawSemiring (Rs s)) ops
  open N.Laws Rs ops using (matmul-entry)
  open import Linear.Sum.Base using (∑)
  import Linear.Shape as Sh

  private
    module R s = Semiring (Rs s)

  -- Each entry of a dense layer: the bias plus a dot product.
  dense-entry : ∀ s b n m x W bias i k →
    R._≈_ s (⟦ dense s b n m ⟧ (x , W , bias) (i , k))
            (R._+_ s (∑ (R.rawSemiring s) (Sh.ι n) (λ j → R._*_ s (x (i , j)) (W (j , k)))) (bias k))
  dense-entry s b n m x W bias i k =
    R.+-congʳ s (matmul-entry s b n m x W i k)
