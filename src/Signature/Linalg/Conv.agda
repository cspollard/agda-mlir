{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Convolution and pooling, for all sizes and strides.
--
-- Each is one mapReduce over Out ⊗ Red with output map π₁ⁱ, reading
-- its input through windows (Linear.Index.Affine):
--
--   conv1d     x : suc (m + q),  w : suc q                → suc m
--   conv2d     x : N × H × W × C,  w : KH × KW × C × F    → N × OH × OW × F
--   sumPool2d  x : N × H × W × C                          → N × OH × OW × C
--   maxPool2d  (floats)
--
-- (the pools are morphisms that supply linalg's shape-only window
-- operand; see pool2d)
--
-- with OH = suc oh, KH = suc kh, H = suc (sh ⋆ oh + kh) at stride sh
-- (likewise for W): the "valid" convolution, as in linalg's
-- conv_2d_nhwc_hwcf.  Sizes are computed, so every side condition
-- holds by computation (only max pooling asks for a float scalar).
--
-- Laws: each entry is the sum over the window (and input channels) of
-- the products, x read at  stride · output index + window index; a max
-- pool's entry is the max over its window (MaxLaws).
------------------------------------------------------------------------

module Signature.Linalg.Conv where

open import Algebra.Bundles using (Semiring)
open import Data.Bool.Base using () renaming (T to True)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Level using (lift)

open import Syntax.Ty
open import Linear.Index using (Prod; 𝟏; ι; _⊗_; Axis; here; left; right; π₁ⁱ; ⌜_⌝)
open import Linear.Index.Affine using (_⇒ᵃ_; ax; win; _,_; _⋆_; winF)
import Linear.Shape as Sh
open import Signature.Arith as Ar using (isFloat)
open import Signature.Linalg using (Linalg; Ins; Tsr; Maps; []; _∷_; map; mapReduce; sumᶜ; maxᶜ; mulBody; both; module Reference)
import Syntax.Free Signature.Linalg.Linalg as F
open import Data.Sum.Base using (inj₁)
open import Signature.Real using (RealOps)
open import Semantics.Lawful using (LawfulMax)
open import Linear.Index using (foldᴾ)
import Syntax.Free Signature.Real.Body as A

------------------------------------------------------------------------
-- 1-d

conv1d : ∀ s m q → Linalg (Ins (ι (suc (m + q)) ∷ ι (suc q) ∷ []) s) (Tsr (ι (suc m)) s)
conv1d s m q =
  mapReduce s sumᶜ {ι (suc m) ⊗ ι (suc q)}
    (win 1 (left here) (right here) ∷ ax (right here) ∷ []) π₁ⁱ (mulBody s)

------------------------------------------------------------------------
-- 2-d, NHWC

-- Window extent along one spatial axis: output suc o, window suc k,
-- stride st.
Ext : (st o k : ℕ) → ℕ
Ext st o k = suc (st ⋆ o + k)

module _ (n oh ow : ℕ) where
  -- Output letters first.
  Out₄ : (c : ℕ) → Prod
  Out₄ c = ι n ⊗ ι (suc oh) ⊗ ι (suc ow) ⊗ ι c

  private
    variable
      c : ℕ
      R : Prod

  aN : Axis (Out₄ c ⊗ R) n
  aN = left (left here)
  aH : Axis (Out₄ c ⊗ R) (suc oh)
  aH = left (right (left here))
  aW : Axis (Out₄ c ⊗ R) (suc ow)
  aW = left (right (right (left here)))
  aC : Axis (Out₄ c ⊗ R) c
  aC = left (right (right (right here)))

conv2d : ∀ s (sh sw : ℕ) {n oh ow kh kw c f : ℕ} →
         Linalg (Ins (ι n ⊗ ι (Ext sh oh kh) ⊗ ι (Ext sw ow kw) ⊗ ι c
                    ∷ ι (suc kh) ⊗ ι (suc kw) ⊗ ι c ⊗ ι f ∷ []) s)
                (Tsr (Out₄ n oh ow f) s)
conv2d s sh sw {n} {oh} {ow} {kh} {kw} {c} {f} =
  mapReduce s sumᶜ {Out₄ n oh ow f ⊗ (ι (suc kh) ⊗ ι (suc kw) ⊗ ι c)}
    ((ax (aN n oh ow) , win sh (aH n oh ow) rH , win sw (aW n oh ow) rW , ax rC)
     ∷ (ax rH , ax rW , ax rC , ax (aC n oh ow))
     ∷ [])
    π₁ⁱ (mulBody s)
  where
  rH = right (left here)
  rW = right (right (left here))
  rC = right (right (right here))

-- Pooling.  linalg infers loop bounds only from plain results, and the
-- window axes appear only inside windows, so (as linalg's own pooling
-- ops do) the generator takes a second, shape-only input of the
-- window's shape, which the body ignores.
Win : (kh kw : ℕ) → Prod
Win kh kw = ι (suc kh) ⊗ ι (suc kw)

pool2d : ∀ s c (sh sw : ℕ) {n oh ow kh kw ch : ℕ} → .(v : _) →
         Linalg (Ins (ι n ⊗ ι (Ext sh oh kh) ⊗ ι (Ext sw ow kw) ⊗ ι ch ∷ Win kh kw ∷ []) s)
                (Tsr (Out₄ n oh ow ch) s)
pool2d s c sh sw {n} {oh} {ow} {kh} {kw} {ch} v =
  mapReduce s c {Out₄ n oh ow ch ⊗ Win kh kw}
    ((ax (aN n oh ow) , win sh (aH n oh ow) rH , win sw (aW n oh ow) rW , ax (aC n oh ow))
     ∷ (ax rH , ax rW)
     ∷ [])
    π₁ⁱ A.π₁ {v}
  where
  rH = right (left here)
  rW = right (right here)

-- The window operand: any tensor of the window's shape (zeros).
window : ∀ s kh kw → 𝟙 F.⇒ Tsr (Win kh kw) s
window s kh kw = F.gen (map s [] (A.gen (inj₁ (Ar.const s 0)) A.∘ A.!))

private
  withWindow : ∀ {s X Y} kh kw → Linalg (Ins (X ∷ Win kh kw ∷ []) s) Y → Tsr X s F.⇒ Y
  withWindow {s} kh kw g = F.gen g F.∘ F.⟨ F.id , F.⟨ window s kh kw F.∘ F.! , F.! ⟩ ⟩

sumPool2d : ∀ s (sh sw : ℕ) {n oh ow kh kw ch : ℕ} →
            Tsr (ι n ⊗ ι (Ext sh oh kh) ⊗ ι (Ext sw ow kw) ⊗ ι ch) s F.⇒ Tsr (Out₄ n oh ow ch) s
sumPool2d s sh sw {kh = kh} {kw} = withWindow kh kw (pool2d s sumᶜ sh sw tt)

maxPool2d : ∀ s .(fl : True (isFloat s)) (sh sw : ℕ) {n oh ow kh kw ch : ℕ} →
            Tsr (ι n ⊗ ι (Ext sh oh kh) ⊗ ι (Ext sw ow kw) ⊗ ι ch) s F.⇒ Tsr (Out₄ n oh ow ch) s
maxPool2d s fl sh sw {kh = kh} {kw} = withWindow kh kw (pool2d s maxᶜ sh sw (both fl tt))

------------------------------------------------------------------------
-- What they compute, over any semiring

module Laws {c ℓ} (Rs : Scalar → Semiring c ℓ) (ops : RealOps (λ s → Semiring.rawSemiring (Rs s))) where
  open Reference (λ s → Semiring.rawSemiring (Rs s)) ops
  import Linear.Einsum
  open import Linear.Sum.Base using (∑)

  private
    module S s = Semiring (Rs s)
    ∑ˢ : ∀ s (U : Sh.Shape) → (Sh.Pos U → S.Carrier s) → S.Carrier s
    ∑ˢ s = ∑ (S.rawSemiring s)

  conv1d-entry : ∀ s m q x w o →
    S._≈_ s (⟦ conv1d s m q ⟧ᴳ (x , w , lift tt) o)
            (∑ˢ s (Sh.ι (suc q)) (λ k → S._*_ s (x (winF 1 o k)) (w k)))
  conv1d-entry s m q x w o =
    Linear.Einsum.scatter-π₁ (Rs s) (ι (suc m)) (ι (suc q)) (λ { (o′ , k) → S._*_ s (x (winF 1 o′ k)) (w k) }) o

  conv2d-entry : ∀ s sh sw {n oh ow kh kw ch f} x w b i j g →
    S._≈_ s (⟦ conv2d s sh sw {n} {oh} {ow} {kh} {kw} {ch} {f} ⟧ᴳ (x , w , lift tt) (b , i , j , g))
            (∑ˢ s ⌜ ι (suc kh) ⊗ ι (suc kw) ⊗ ι ch ⌝ (λ { (p , q , k) →
               S._*_ s (x (b , winF sh i p , winF sw j q , k)) (w (p , q , k , g)) }))
  conv2d-entry s sh sw {n} {oh} {ow} {kh} {kw} {ch} {f} x w b i j g =
    Linear.Einsum.scatter-π₁ (Rs s) (Out₄ n oh ow f) (ι (suc kh) ⊗ ι (suc kw) ⊗ ι ch)
      (λ { ((b′ , i′ , j′ , g′) , (p , q , k)) →
             S._*_ s (x (b′ , winF sh i′ p , winF sw j′ q , k)) (w (p , q , k , g′)) })
      (b , i , j , g)

  sumPool2d-entry : ∀ s sh sw {n oh ow kh kw ch} x b i j k →
    S._≈_ s (⟦ sumPool2d s sh sw {n} {oh} {ow} {kh} {kw} {ch} ⟧ x (b , i , j , k))
            (∑ˢ s ⌜ ι (suc kh) ⊗ ι (suc kw) ⌝ (λ { (p , q) → x (b , winF sh i p , winF sw j q , k) }))
  sumPool2d-entry s sh sw {n} {oh} {ow} {kh} {kw} {ch} x b i j k =
    Linear.Einsum.scatter-π₁ (Rs s) (Out₄ n oh ow ch) (Win kh kw)
      (λ { ((b′ , i′ , j′ , k′) , (p , q)) → x (b′ , winF sh i′ p , winF sw j′ q , k′) }) (b , i , j , k)

------------------------------------------------------------------------
-- Max pooling, in every model whose max with −∞ is lawful: an entry is
-- the max over its window (a fold over Win; only the monoid laws of
-- (⊔, −∞) are used, Linear.Prod.Fold).

module MaxLaws {c ℓ} (Rs : Scalar → Semiring c ℓ) (ops : RealOps (λ s → Semiring.rawSemiring (Rs s)))
               (s : Scalar) (Lm : LawfulMax Rs ops s) where
  open Reference (λ s → Semiring.rawSemiring (Rs s)) ops
  open Semiring (Rs s) using (_≈_)
  open RealOps ops using (_⊔_; -∞)
  open import Linear.Prod.Fold (LawfulMax.monoid Lm) using (fold-π₁)

  maxPool2d-entry : ∀ .(fl : True (isFloat s)) sh sw {n oh ow kh kw ch} x b i j k →
    ⟦ maxPool2d s fl sh sw {n} {oh} {ow} {kh} {kw} {ch} ⟧ x (b , i , j , k)
      ≈ foldᴾ (-∞ s) (_⊔_ s) (Win kh kw) (λ { (p , q) → x (b , winF sh i p , winF sw j q , k) })
  maxPool2d-entry fl sh sw {n} {oh} {ow} {kh} {kw} {ch} x b i j k =
    fold-π₁ (Out₄ n oh ow ch) (Win kh kw) (b , i , j , k)
      (λ { ((b′ , i′ , j′ , k′) , (p , q)) → x (b′ , winF sh i′ p , winF sw j′ q , k′) })
