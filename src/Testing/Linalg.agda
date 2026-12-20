{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- End-to-end tests of the linalg generators (Signature.Linalg).
--
-- A fixed family of programs at f32, f64, i32 and i64:
--   contractions as mapReduce (matmul and transposes, outer, dot,
--     diagonal, matvec);
--   pointwise maps (sum, bias broadcast, x·x + 1, three-input x·y + z);
--   reductions (row sums, total);
--   unfused pipelines reduce ∘ map, and the same after the proven
--     `fuse` pass (Signature.Linalg.Fuse);
-- and at f32/f64 only: softmax along rows and columns (NN.Softmax),
-- also after `fuse`, a max reduction, a map using sub/div/exp, and the
-- activation functions of Surface.Derived (tanh, logistic, hardSigmoid,
-- leakyReLU, silu, elu, softplus) on 11 inputs a − 5 (−5 … 5) and, for
-- all but softplus, on 20 a − 100 (−100 … 100, where exp overflows or
-- underflows at f32 and the stable forms matter).  Softplus is not
-- compared at the wide range: its stable form max (x, 0) + log (1 +
-- exp (−∣x∣)) differs from the exact value by up to 2⁻²⁴ in absolute
-- terms (log of a number rounded to 1; PLAN.md §1.8), which a relative
-- tolerance cannot accept where the value is below 1e-3.
-- Each is emitted as a func; main builds the inputs as dense
-- constants, calls it, and prints every output element in row-major
-- order.  `expected` prints the oracle's values (Semantics.Float).
-- Inputs are small integers.  Expected lines are tagged with the
-- scalar type: integers must match exactly, floats to a tolerance.
------------------------------------------------------------------------

module Testing.Linalg where

open import Linear.NatDiv using (_%′_)

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Float.Base as Float using ()
open import Data.List.Base as List using (List; []; _∷_; upTo; concatMap)
open import Data.Nat.ListAction using (product)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<ᵇ_; _^_; _∸_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_) renaming (_×_ to _∧_)
open import Data.String.Base using (String; _++_; intersperse; unlines)
open import Data.Unit.Base using (tt)
open import Function.Base using (case_of_)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Syntax.Ty
open import Linear.Index hiding (⟦_⟧)
open import Linear.Index.Affine using (_⇒ᵃ_; unit; ax; win; _,_; fromⁱ)
open import Linear.Shape.Flat using (toFin)
open import Signature.Linalg
open import Signature.Linalg.Fuse using (fuse)
open import Signature.Linalg.MapFuse using (mfuse)
open import Signature.Arith as Ar using (Arith; literal)
open import Signature.Real using (Body)
import Syntax.Free Body as A
open import NN.Softmax using (softmax; softmaxPF; softmaxNaive)
open import NN.Layer using (model)
import NN.Stack as St
import NN.Set as NSet
import NN.Graph as NG
import NN.LayerNorm as NL
import NN.Attention as NA
import NN.Transformer as NT
import Data.Vec.Base as Vec
import Surface.Linalg as Su
import Surface.Derived as Sd
import Syntax.Term Body as B
open import Signature.Linalg.Einsum using (einsum)
import Signature.Linalg.Named as N
import Signature.Linalg.Conv as C
open import Data.Bool.Base using () renaming (T to True)
open import Data.Sum.Base using (inj₁; inj₂)
import Syntax.Free Linalg as L
open import Semantics.Float using (oracle; oracleOps)
open import Codegen.Emit using (showScalar; showTy; module Emit)
open import Codegen.Functor Linalg using (emit)
open import Signature.Linalg.DecEq using (eqLinalg)
open import Codegen.CSE Linalg eqLinalg using (cseC)

------------------------------------------------------------------------
-- Cases

record Case : Set where
  constructor mkCase
  field
    sc   : Scalar
    Ins′ : List Prod
    Out  : Prod
    prog : Ins Ins′ sc L.⇒ Tsr Out sc

-- Axes of a three-axis iteration shape a ⊗ b ⊗ c, and of a ⊗ b.
x0 : ∀ {a b c} → Axis (ι a ⊗ ι b ⊗ ι c) a
x0 = left here
x1 : ∀ {a b c} → Axis (ι a ⊗ ι b ⊗ ι c) b
x1 = right (left here)
x2 : ∀ {a b c} → Axis (ι a ⊗ ι b ⊗ ι c) c
x2 = right (right here)

y0 : ∀ {a b} → Axis (ι a ⊗ ι b) a
y0 = left here
y1 : ∀ {a b} → Axis (ι a ⊗ ι b) b
y1 = right here

-- Bodies (Arith programs on one scalar per input).
module Bodies (s : Scalar) where
  open A using (_⇒_; _∘_; gen; π₁; π₂; ⟨_,_⟩; !)
  open Ar using (S)

  a₀ : ∀ {X} → S s × X ⇒ S s
  a₀ = π₁
  a₁ : ∀ {X} → S s × (S s × X) ⇒ S s
  a₁ = π₁ ∘ π₂
  a₂ : ∀ {X} → S s × (S s × (S s × X)) ⇒ S s
  a₂ = π₁ ∘ π₂ ∘ π₂

  mul′ add′ : ∀ {X} → S s × (S s × X) ⇒ S s
  mul′ = gen (inj₁ (Ar.mul s)) ∘ ⟨ a₀ , a₁ ⟩
  add′ = gen (inj₁ (Ar.add s)) ∘ ⟨ a₀ , a₁ ⟩

  sq1 : S s × 𝟙 ⇒ S s     -- x·x + 1
  sq1 = gen (inj₁ (Ar.add s)) ∘ ⟨ gen (inj₁ (Ar.mul s)) ∘ ⟨ a₀ , a₀ ⟩ , gen (inj₁ (Ar.const s 1)) ∘ ! ⟩

  fma : S s × (S s × (S s × 𝟙)) ⇒ S s   -- x·y + z
  fma = gen (inj₁ (Ar.add s)) ∘ ⟨ mul′ , a₂ ⟩

open L using (_⇒_; gen; _∘_)

contr : ∀ s {Z S₁ S₂ T} (f₁ : Z ⇒ᵃ S₁) (f₂ : Z ⇒ᵃ S₂) (g : Z ⇒ⁱ T) → .{_ : _} → Case
contr s {S₁ = S₁} {S₂} {T} f₁ f₂ g {v} =
  mkCase s (S₁ ∷ S₂ ∷ []) T (gen (mapReduce s sumᶜ (f₁ ∷ f₂ ∷ []) g (Bodies.mul′ s) {v}))

-- Unfused matmul pipeline: a pointwise product on Z, then a reduction.
matmulUnfused : ∀ s → Ins (ι 2 ⊗ ι 3 ∷ ι 3 ⊗ ι 4 ∷ []) s ⇒ Tsr (ι 2 ⊗ ι 4) s
matmulUnfused s =
  gen (reduce s sumᶜ {ι 2 ⊗ ι 3 ⊗ ι 4} (ax x0 , ax x2))
  ∘ gen (map s ((ax x0 , ax x1) ∷ (ax x1 , ax x2) ∷ []) (Bodies.mul′ s))

-- The pass fuses it into one generic.
_ : fuse (matmulUnfused f32)
  ≡ gen (mapReduce f32 sumᶜ ((ax x0 , ax x1) ∷ (ax x1 , ax x2) ∷ []) (ax x0 , ax x2) (Bodies.mul′ f32))
_ = refl

-- A map reading another map's result transposed.
sqT : ∀ s → Ins (ι 2 ⊗ ι 3 ∷ []) s L.⇒ Tsr (ι 3 ⊗ ι 2) s
sqT s = Su.fun₁ (λ x → Su.map₁ (ax y1 , ax y0) (λ a → a Su.+ Su.lit 1)
                                 (Su.map₁ Su.id′ (λ a → a Su.* a) x)) ∘ L.π₁

forScalar : Scalar → List Case
forScalar s =
  -- contractions
    contr s {ι 2 ⊗ ι 3 ⊗ ι 4} (ax x0 , ax x1) (ax x1 , ax x2) (ax x0 , ax x2)   -- matmul
  ∷ contr s {ι 2 ⊗ ι 3 ⊗ ι 4} (ax x1 , ax x0) (ax x1 , ax x2) (ax x0 , ax x2)   -- xᵀ y
  ∷ contr s {ι 2 ⊗ ι 3 ⊗ ι 4} (ax x0 , ax x1) (ax x1 , ax x2) (ax x2 , ax x0)   -- (x y)ᵀ
  ∷ contr s {ι 2 ⊗ ι 3} (ax y0) (ax y1) (ax y0 , ax y1)                       -- outer
  ∷ contr s {ι 5} (ax here) (ax here) unit                                     -- dot
  ∷ contr s {ι 3} (ax here , ax here) (ax here) (ax here)                      -- diagonal
  ∷ contr s {ι 3 ⊗ ι 4} (ax y0 , ax y1) (ax y1) (ax y0)                        -- matvec
  -- pointwise maps
  ∷ mkCase s (ι 2 ⊗ ι 3 ∷ ι 2 ⊗ ι 3 ∷ []) (ι 2 ⊗ ι 3)
      (gen (map s {ι 2 ⊗ ι 3} ((ax y0 , ax y1) ∷ (ax y0 , ax y1) ∷ []) (Bodies.add′ s)))
  ∷ mkCase s (ι 2 ⊗ ι 3 ∷ ι 3 ∷ []) (ι 2 ⊗ ι 3)                              -- bias
      (gen (map s {ι 2 ⊗ ι 3} ((ax y0 , ax y1) ∷ ax y1 ∷ []) (Bodies.add′ s)))
  ∷ mkCase s (ι 4 ∷ []) (ι 4)
      (gen (map s {ι 4} (ax here ∷ []) (Bodies.sq1 s)))
  ∷ mkCase s (ι 2 ⊗ ι 3 ∷ ι 3 ∷ ι 2 ∷ []) (ι 2 ⊗ ι 3)
      (gen (map s {ι 2 ⊗ ι 3} ((ax y0 , ax y1) ∷ ax y1 ∷ ax y0 ∷ []) (Bodies.fma s)))
  -- reductions
  ∷ mkCase s (ι 3 ⊗ ι 4 ∷ []) (ι 3)
      (gen (reduce s sumᶜ {ι 3 ⊗ ι 4} (ax y0)) ∘ L.π₁)
  ∷ mkCase s (ι 3 ⊗ ι 4 ∷ []) 𝟏
      (gen (reduce s sumᶜ {ι 3 ⊗ ι 4} unit) ∘ L.π₁)
  -- unfused, and fused by the pass
  ∷ mkCase s (ι 2 ⊗ ι 3 ∷ ι 3 ⊗ ι 4 ∷ []) (ι 2 ⊗ ι 4) (matmulUnfused s)
  ∷ mkCase s (ι 2 ⊗ ι 3 ∷ ι 3 ⊗ ι 4 ∷ []) (ι 2 ⊗ ι 4) (fuse (matmulUnfused s))
  -- map into map: (x·x)ᵀ + 1, unfused and fused by mfuse
  ∷ mkCase s (ι 2 ⊗ ι 3 ∷ []) (ι 3 ⊗ ι 2) (sqT s)
  ∷ mkCase s (ι 2 ⊗ ι 3 ∷ []) (ι 3 ⊗ ι 2) (mfuse (sqT s))
  -- named ops (einsums generic in their sizes, used at 3 4 / 4)
  ∷ mkCase s (ι 3 ⊗ ι 4 ∷ ι 4 ⊗ ι 2 ∷ []) (ι 3 ⊗ ι 2) (gen (N.matmul s 3 4 2))
  ∷ mkCase s (ι 3 ⊗ ι 4 ∷ ι 4 ∷ []) (ι 3) (gen (N.matvec s 3 4))
  ∷ mkCase s (ι 4 ∷ ι 4 ∷ []) 𝟏 (gen (N.dot s 4))
  ∷ mkCase s (ι 3 ∷ ι 4 ∷ []) (ι 3 ⊗ ι 4) (gen (N.outer s 3 4))
  ∷ mkCase s (ι 4 ⊗ ι 4 ∷ []) 𝟏 (gen (N.trace s 4))
  -- convolution and pooling (windows; sizes and strides generic)
  ∷ mkCase s (ι 6 ∷ ι 3 ∷ []) (ι 4) (gen (C.conv1d s 3 2))
  ∷ mkCase s (ι 2 ⊗ ι 4 ⊗ ι 4 ⊗ ι 2 ∷ ι 2 ⊗ ι 3 ⊗ ι 2 ⊗ ι 3 ∷ []) (ι 2 ⊗ ι 3 ⊗ ι 2 ⊗ ι 3)
      (gen (C.conv2d s 1 1 {2} {2} {1} {1} {2} {2} {3}))
  ∷ mkCase s (ι 1 ⊗ ι 4 ⊗ ι 3 ⊗ ι 2 ∷ ι 2 ⊗ ι 1 ⊗ ι 2 ⊗ ι 2 ∷ []) (ι 1 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2)   -- stride 2
      (gen (C.conv2d s 2 2 {1} {1} {1} {1} {0} {2} {2}))
  -- many input channels: 40 = 5 chunks of 8, and 19 = 8 + 8 + 3 (the
  -- schedule cuts the channel loop into chunks of at most 8)
  ∷ mkCase s (ι 1 ⊗ ι 3 ⊗ ι 3 ⊗ ι 40 ∷ ι 2 ⊗ ι 2 ⊗ ι 40 ⊗ ι 2 ∷ []) (ι 1 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2)
      (gen (C.conv2d s 1 1 {1} {1} {1} {1} {1} {40} {2}))
  ∷ mkCase s (ι 1 ⊗ ι 3 ⊗ ι 3 ⊗ ι 19 ∷ ι 2 ⊗ ι 2 ⊗ ι 19 ⊗ ι 2 ∷ []) (ι 1 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2)
      (gen (C.conv2d s 1 1 {1} {1} {1} {1} {1} {19} {2}))
  ∷ mkCase s (ι 1 ⊗ ι 4 ⊗ ι 4 ⊗ ι 2 ∷ []) (ι 1 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2)
      (C.sumPool2d s 2 2 {1} {1} {1} {1} {1} {2} ∘ L.π₁)
  ∷ mkCase s (ι 1 ⊗ ι 5 ⊗ ι 4 ⊗ ι 1 ∷ []) (ι 1 ⊗ ι 3 ⊗ ι 2 ⊗ ι 1)                    -- 3x3 window, stride 1
      (C.sumPool2d s 1 1 {1} {2} {1} {2} {2} {1} ∘ L.π₁)
  -- window scatter (scatterᵃ): sums over the fibres of a window map; the
  -- output map is an affine map with windows.  Strides 1, 2 and 3 (at 3 some
  -- outputs are never reached and stay 0), with extra plain axes, a dropped
  -- axis (parallel, parallel, reduction × 3: a loop pattern the schedule
  -- tiles for an ordinary contraction, see the contraction below, but not
  -- for a scatter, whose output map is not a projection: test/linalg.sh
  -- checks that it is left alone), a window with four plain axes and a
  -- dropped one (parallel × 4, reduction × 3, the convolution pattern),
  -- and a pooling-shaped map.
  ∷ mkCase s (ι 3 ⊗ ι 2 ∷ []) (ι 4) (gen (scatterᵃ s (win 1 y0 y1)) ∘ L.π₁)
  ∷ mkCase s (ι 3 ⊗ ι 2 ∷ []) (ι 6) (gen (scatterᵃ s (win 2 y0 y1)) ∘ L.π₁)
  ∷ mkCase s (ι 2 ⊗ ι 2 ∷ []) (ι 5) (gen (scatterᵃ s (win 3 y0 y1)) ∘ L.π₁)
  ∷ mkCase s (ι 2 ⊗ ι 3 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2 ∷ []) (ι 2 ⊗ ι 3 ⊗ ι 3)
      (gen (scatterᵃ s (ax (left here) , ax (right (left here)) , win 1 (right (right (left here))) (right (right (right (left here)))))) ∘ L.π₁)
  ∷ mkCase s (ι 2 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2 ∷ []) (ι 2 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2 ⊗ ι 3)
      (gen (scatterᵃ s (ax (left here) , ax (right (left here)) , ax (right (right (left here)))
                       , ax (right (right (right (left here))))
                       , win 1 (right (right (right (right (left here)))))
                               (right (right (right (right (right (left here)))))))) ∘ L.π₁)
  ∷ mkCase s (ι 2 ⊗ ι 3 ⊗ ι 2 ∷ []) (ι 3 ⊗ ι 2)                                   -- plain axes in any order
      (gen (scatterᵃ s (ax (right (left here)) , ax (left here))) ∘ L.π₁)
  ∷ mkCase s (ι 2 ⊗ ι 3 ∷ ι 2 ⊗ ι 3 ∷ []) (ι 3 ⊗ ι 2)   -- the same (no reduction axis), fed by a fusible map
      (gen (scatterᵃ s (ax y1 , ax y0))
       ∘ gen (map s {ι 2 ⊗ ι 3} ((ax y0 , ax y1) ∷ (ax y0 , ax y1) ∷ []) (Bodies.add′ s)))
  ∷ mkCase s ((ι 2 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2) ⊗ (ι 2 ⊗ ι 2) ∷ []) (ι 2 ⊗ ι 4 ⊗ ι 4 ⊗ ι 2)    -- pooling-shaped
      (gen (scatterᵃ s (ax (left (left here)) , win 2 (left (right (left here))) (right (left here))
                       , win 2 (left (right (right (left here)))) (right (right here))
                       , ax (left (right (right (right here)))))) ∘ L.π₁)
  -- a contraction with the loop pattern of the scatter above (parallel,
  -- parallel, reduction × 3): the schedule tiles and vectorizes it
  ∷ mkCase s (ι 2 ⊗ ι 3 ⊗ ι 2 ⊗ ι 2 ∷ ι 3 ⊗ ι 2 ⊗ ι 2 ⊗ ι 4 ∷ []) (ι 2 ⊗ ι 4)
      (gen (einsum s "ijkl,jklm->im" _))
  -- einsum by named axes
  ∷ mkCase s (ι 2 ⊗ ι 3 ∷ []) (ι 3 ⊗ ι 2) (gen (einsum s "ij->ji" _))       -- transpose
  ∷ mkCase s (ι 3 ⊗ ι 3 ∷ []) 𝟏 (gen (einsum s "ii->" _))                     -- trace
  ∷ mkCase s (ι 3 ⊗ ι 3 ∷ []) (ι 3) (gen (einsum s "ii->i" _))                -- diagonal
  ∷ mkCase s (ι 2 ⊗ ι 2 ⊗ ι 3 ∷ ι 2 ⊗ ι 3 ⊗ ι 4 ∷ []) (ι 2 ⊗ ι 2 ⊗ ι 4)              -- batch matmul
      (gen (einsum s "bij,bjk->bik" _))
  ∷ mkCase s (ι 2 ⊗ ι 3 ∷ ι 3 ⊗ ι 4 ∷ ι 4 ⊗ ι 2 ∷ []) (ι 2 ⊗ ι 2)                   -- chain x y z
      (gen (einsum s "ij,jk,kl->il" _))
  ∷ mkCase s (ι 2 ⊗ ι 3 ∷ ι 3 ⊗ ι 4 ∷ []) (ι 4)                                      -- column sums of x y
      (Su.fun₂ (λ x y →
         Su.let′ (Su.einsum₂ "ij,jk->ik" x y) λ t →
         Su.einsum₁ "ik->k" t)
       ∘ L.⟨ L.π₁ , L.π₁ ∘ L.π₂ ⟩)
  ∷ []

-- A convolutional layer: conv2d (2x2, 2 → 2 channels), a shifted ReLU
-- max(a - 40, 0), and a 2x2 max pool at stride 2.
cnn : ∀ s .(fl : True (Ar.isFloat s)) →
      Ins (ι 1 ⊗ ι 5 ⊗ ι 5 ⊗ ι 2 ∷ ι 2 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2 ∷ []) s L.⇒ Tsr (ι 1 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2) s
cnn s fl =
  C.maxPool2d s fl 2 2 {1} {1} {1} {1} {1} {2}
  ∘ Su.fun₁ (λ x → Su.map₁ Su.id′ (λ a → max (a - Su.lit 40) (Su.lit 0)) x)
  ∘ gen (C.conv2d s 1 1 {1} {3} {3} {1} {1} {2} {2})
  where open Su.Float s fl

-- A pointwise activation on 11 inputs, after an affine change of the
-- inputs 0 … 10 (value 3k mod 11 is a permutation of them).
activation : ∀ s .(fl : True (Ar.isFloat s)) → ℕ → ℕ →
             (∀ {Γ} → B.Tm Γ (Ar.S s) → B.Tm Γ (Ar.S s)) → Case
activation s fl scale shift f =
  mkCase s (ι 11 ∷ []) (ι 11)
    (Su.fun₁ (λ x → Su.map₁ Su.id′ (λ a → f ((Su.lit scale Su.* a) - Su.lit shift)) x) ∘ L.π₁)
  where open Su.Float s fl

activations : ∀ s .(fl : True (Ar.isFloat s)) → List Case
activations s fl =
    activation s fl 1 5 (Sd.tanh s fl)
  ∷ activation s fl 1 5 (Sd.logistic s fl)
  ∷ activation s fl 1 5 (Sd.hardSigmoid s fl)
  ∷ activation s fl 1 5 (Sd.leakyReLU s fl 1 100)
  ∷ activation s fl 1 5 (Sd.silu s fl)
  ∷ activation s fl 1 5 (Sd.elu s fl 1 1)
  ∷ activation s fl 1 5 (Sd.softplus s fl)
  ∷ activation s fl 20 100 (Sd.tanh s fl)
  ∷ activation s fl 20 100 (Sd.logistic s fl)
  ∷ activation s fl 20 100 (Sd.hardSigmoid s fl)
  ∷ activation s fl 20 100 (Sd.leakyReLU s fl 1 100)
  ∷ activation s fl 20 100 (Sd.silu s fl)
  ∷ activation s fl 20 100 (Sd.elu s fl 1 1)
  ∷ []

-- Pieces of the deep-sets, graph and attention models (NN.Stack,
-- NN.Set, ...): a dense layer over a batch of shape ι 2 ⊗ ι 3, and a
-- deep-sets network (4 elements of dimension 2, φ: 2 → 3 → 3, ρ: 3 → 2 → 1)
-- with a shifted ReLU max (a − 20, 0), whose parameters are the inputs
-- after the elements.
module Models (s : Scalar) .(fl : True (Ar.isFloat s)) where
  open Su.Float s fl

  p₀ : ∀ {A B C D E F G H I : Prod} → Ins (A ∷ B ∷ C ∷ D ∷ E ∷ F ∷ G ∷ H ∷ I ∷ []) s L.⇒ Tsr A s
  p₀ = L.π₁
  p₁ : ∀ {A B C D E F G H I : Prod} → Ins (A ∷ B ∷ C ∷ D ∷ E ∷ F ∷ G ∷ H ∷ I ∷ []) s L.⇒ Tsr B s
  p₁ = L.π₁ ∘ L.π₂
  p₂ : ∀ {A B C D E F G H I : Prod} → Ins (A ∷ B ∷ C ∷ D ∷ E ∷ F ∷ G ∷ H ∷ I ∷ []) s L.⇒ Tsr C s
  p₂ = L.π₁ ∘ L.π₂ ∘ L.π₂
  p₃ : ∀ {A B C D E F G H I : Prod} → Ins (A ∷ B ∷ C ∷ D ∷ E ∷ F ∷ G ∷ H ∷ I ∷ []) s L.⇒ Tsr D s
  p₃ = L.π₁ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂
  p₄ : ∀ {A B C D E F G H I : Prod} → Ins (A ∷ B ∷ C ∷ D ∷ E ∷ F ∷ G ∷ H ∷ I ∷ []) s L.⇒ Tsr E s
  p₄ = L.π₁ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂
  p₅ : ∀ {A B C D E F G H I : Prod} → Ins (A ∷ B ∷ C ∷ D ∷ E ∷ F ∷ G ∷ H ∷ I ∷ []) s L.⇒ Tsr F s
  p₅ = L.π₁ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂
  p₆ : ∀ {A B C D E F G H I : Prod} → Ins (A ∷ B ∷ C ∷ D ∷ E ∷ F ∷ G ∷ H ∷ I ∷ []) s L.⇒ Tsr G s
  p₆ = L.π₁ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂
  p₇ : ∀ {A B C D E F G H I : Prod} → Ins (A ∷ B ∷ C ∷ D ∷ E ∷ F ∷ G ∷ H ∷ I ∷ []) s L.⇒ Tsr H s
  p₇ = L.π₁ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂
  p₈ : ∀ {A B C D E F G H I : Prod} → Ins (A ∷ B ∷ C ∷ D ∷ E ∷ F ∷ G ∷ H ∷ I ∷ []) s L.⇒ Tsr I s
  p₈ = L.π₁ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂ ∘ L.π₂

  shiftedReLU : Su.Body₁ s
  shiftedReLU = λ a → max (a - Su.lit 20) (Su.lit 0)

  -- denseᶻ on the batch shape ι 2 ⊗ ι 3: x (2×3×4), W (4×2), b (2).
  denseZ : Ins ((ι 2 ⊗ ι 3) ⊗ ι 4 ∷ ι 4 ⊗ ι 2 ∷ ι 2 ∷ []) s L.⇒ Tsr ((ι 2 ⊗ ι 3) ⊗ ι 2) s
  denseZ = Su.fun₃ (λ x w b → St.denseᶻ {Z = ι 2 ⊗ ι 3} (λ _ _ → _) x (w Su., b))
           ∘ L.⟨ L.π₁ , L.⟨ L.π₁ ∘ L.π₂ , L.π₁ ∘ L.π₂ ∘ L.π₂ ⟩ ⟩

  setNet : Ins (ι 4 ⊗ ι 2 ∷ ι 2 ⊗ ι 3 ∷ ι 3 ∷ ι 3 ⊗ ι 3 ∷ ι 3 ∷ ι 3 ⊗ ι 2 ∷ ι 2 ∷ ι 2 ⊗ ι 1 ∷ ι 1 ∷ []) s
           L.⇒ Tsr (ι 1 ⊗ ι 1) s
  setNet = model (NSet.setNet s fl shiftedReLU 4 2 (3 Vec.∷ Vec.[]) 3 (2 Vec.∷ Vec.[]) 1 _ (λ _ _ → _) (λ _ _ → _))
           ∘ L.⟨ p₀ , L.⟨ L.⟨ L.⟨ p₁ , p₂ ⟩ , L.⟨ p₃ , p₄ ⟩ ⟩ , L.⟨ L.⟨ p₅ , p₆ ⟩ , L.⟨ p₇ , p₈ ⟩ ⟩ ⟩ ⟩

-- A message-passing network on 3 nodes (NN.Graph): one round (edge
-- features 2, node states 2; φ: split layer 2 + 2 → 3, then 3 → 3; sum
-- over neighbours; ρ: 3 → 2)
-- (the readout is NN.Set's deepSet, tested by setNet).  The inputs are E,
-- h and the parameters, in the order of the layer's parameter object.
module GraphModels (s : Scalar) .(fl : True (Ar.isFloat s)) where
  open Su.Float s fl

  nth : Prod → List Prod → ℕ → Prod
  nth S Ss       zero    = S
  nth S []       (suc k) = S
  nth S (T ∷ Ts) (suc k) = nth T Ts k

  pr : ∀ S Ss k → Ins (S ∷ Ss) s L.⇒ Tsr (nth S Ss k) s
  pr S Ss       zero    = L.π₁
  pr S []       (suc k) = L.π₁
  pr S (T ∷ Ts) (suc k) = pr T Ts k ∘ L.π₂

  shiftedReLU : Su.Body₁ s
  shiftedReLU = λ a → max (a - Su.lit 20) (Su.lit 0)

  S₀ : Prod
  S₀ = (ι 3 ⊗ ι 3) ⊗ ι 2
  Ss₀ : List Prod
  Ss₀ = ι 3 ⊗ ι 2                                                      -- h
      ∷ ι 2 ⊗ ι 3 ∷ ι 2 ⊗ ι 3 ∷ ι 3 ∷ ι 3 ⊗ ι 3 ∷ ι 3                  -- split, dense 3 3
      ∷ ι 3 ⊗ ι 2 ∷ ι 2 ∷ []                                           -- ρ: 3 → 2

  x : ∀ k → Ins (S₀ ∷ Ss₀) s L.⇒ Tsr (nth S₀ Ss₀ k) s
  x k = pr S₀ Ss₀ k

  net = NG.roundˡ s fl shiftedReLU 3 2 2 (3 Vec.∷ Vec.[]) 3 Vec.[] 2

  graphNet : Ins (S₀ ∷ Ss₀) s L.⇒ Tsr (ι 3 ⊗ ι 2) s
  graphNet = model net ∘ L.⟨ L.⟨ x 0 , x 1 ⟩ ,
    L.⟨ L.⟨ L.⟨ L.⟨ x 2 , x 3 ⟩ , x 4 ⟩ , L.⟨ x 5 , x 6 ⟩ ⟩ , L.⟨ x 7 , x 8 ⟩ ⟩ ⟩

-- Layer norm, attention and a transformer block (NN.LayerNorm,
-- NN.Attention, NN.Transformer), on 3 tokens of width 4 (layer norm) or
-- 2 (attention: 2 tokens, 1 head of width 1).
module AttnModels (s : Scalar) .(fl : True (Ar.isFloat s)) where
  open GraphModels s fl using (pr)

  lnShapes : List Prod
  lnShapes = ι 3 ⊗ ι 4 ∷ ι 4 ∷ ι 4 ∷ []

  layerNorm : Ins lnShapes s L.⇒ Tsr (ι 3 ⊗ ι 4) s
  layerNorm = model (NL.layerNorm s fl 3 4) ∘ L.⟨ pr _ _ 0 , L.⟨ pr _ _ 1 , pr _ _ 2 ⟩ ⟩

  attnShapes : List Prod
  attnShapes = ι 2 ⊗ ι 2 ∷ ι 2 ⊗ ι 1 ⊗ ι 1 ∷ ι 2 ⊗ ι 1 ⊗ ι 1 ∷ ι 2 ⊗ ι 1 ⊗ ι 1 ∷ ι 1 ⊗ ι 1 ⊗ ι 2 ∷ []

  attention : Ins attnShapes s L.⇒ Tsr (ι 2 ⊗ ι 2) s
  attention = model (NA.attention s fl 2 2 1 1) ∘
    L.⟨ pr _ _ 0 , L.⟨ L.⟨ pr _ _ 1 , pr _ _ 2 ⟩ , L.⟨ pr _ _ 3 , pr _ _ 4 ⟩ ⟩ ⟩

  -- The additive mask (NN.Attention.maskedAttnᵗ): x, an n × n mask, the weights.
  maskedShapes : List Prod
  maskedShapes = ι 2 ⊗ ι 2 ∷ ι 2 ⊗ ι 2 ∷ ι 2 ⊗ ι 1 ⊗ ι 1 ∷ ι 2 ⊗ ι 1 ⊗ ι 1 ∷ ι 2 ⊗ ι 1 ⊗ ι 1 ∷ ι 1 ⊗ ι 1 ⊗ ι 2 ∷ []

  masked : Ins maskedShapes s L.⇒ Tsr (ι 2 ⊗ ι 2) s
  masked = Su.fun₃ (λ x m p → NA.maskedAttnᵗ s fl {2} {2} {1} {1} x m p) ∘
    L.⟨ pr _ _ 0 , L.⟨ pr _ _ 1 , L.⟨ L.⟨ pr _ _ 2 , pr _ _ 3 ⟩ , L.⟨ pr _ _ 4 , pr _ _ 5 ⟩ ⟩ ⟩ ⟩

  blockShapes : List Prod
  blockShapes = attnShapes List.++ (ι 2 ⊗ ι 3 ∷ ι 3 ∷ ι 3 ⊗ ι 2 ∷ ι 2 ∷ [])

  block : Ins blockShapes s L.⇒ Tsr (ι 2 ⊗ ι 2) s
  block = model (NT.block s fl 2 2 1 1 3) ∘
    L.⟨ pr _ _ 0 , L.⟨ L.⟨ L.⟨ pr _ _ 1 , pr _ _ 2 ⟩ , L.⟨ pr _ _ 3 , pr _ _ 4 ⟩ ⟩
                     , L.⟨ L.⟨ pr _ _ 5 , pr _ _ 6 ⟩ , L.⟨ pr _ _ 7 , pr _ _ 8 ⟩ ⟩ ⟩ ⟩

-- Float-only programs.  softmax is written in the surface syntax
-- (m and e shared: 4 generics), softmaxPF point-free (6 generics).
forFloat : (s : Scalar) → .(fl : True (Ar.isFloat s)) → List Case
forFloat s fl =
    mkCase s (ι 3 ⊗ ι 5 ∷ []) (ι 3 ⊗ ι 5) (softmax s fl {ι 3 ⊗ ι 5} (ax y0) _ ∘ L.π₁)     -- rows
  ∷ mkCase s (ι 3 ⊗ ι 5 ∷ []) (ι 3 ⊗ ι 5) (softmax s fl {ι 3 ⊗ ι 5} (ax y1) _ ∘ L.π₁)     -- columns
  ∷ mkCase s (ι 3 ⊗ ι 5 ∷ []) (ι 3 ⊗ ι 5) (softmaxPF s fl {ι 3 ⊗ ι 5} (ax y0) _)
  ∷ mkCase s (ι 3 ⊗ ι 5 ∷ []) (ι 3 ⊗ ι 5) (softmaxNaive s fl {ι 3 ⊗ ι 5} (ax y0) _)   -- no max
  ∷ mkCase s (ι 3 ⊗ ι 5 ∷ []) (ι 3 ⊗ ι 5) (fuse (softmaxPF s fl {ι 3 ⊗ ι 5} (ax y0) _))
  ∷ mkCase s (ι 3 ⊗ ι 5 ∷ []) (ι 3 ⊗ ι 5) (mfuse (fuse (softmaxPF s fl {ι 3 ⊗ ι 5} (ax y0) _)))
  ∷ mkCase s (ι 3 ⊗ ι 4 ∷ []) (ι 4)                                                   -- column max
      (gen (reduce s maxᶜ {ι 3 ⊗ ι 4} (ax y1) {both fl _}) ∘ L.π₁)
  ∷ mkCase s (ι 1 ⊗ ι 4 ⊗ ι 4 ⊗ ι 2 ∷ []) (ι 1 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2)                  -- 2x2 max pool
      (C.maxPool2d s fl 2 2 {1} {1} {1} {1} {1} {2} ∘ L.π₁)
  ∷ mkCase s (ι 1 ⊗ ι 5 ⊗ ι 5 ⊗ ι 2 ∷ ι 2 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2 ∷ []) (ι 1 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2)  -- CNN layer
      (cnn s fl)
  ∷ mkCase s (ι 1 ⊗ ι 5 ⊗ ι 5 ⊗ ι 2 ∷ ι 2 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2 ∷ []) (ι 1 ⊗ ι 2 ⊗ ι 2 ⊗ ι 2)
      (mfuse (cnn s fl))
  ∷ mkCase s (ι 2 ⊗ ι 3 ∷ ι 2 ⊗ ι 3 ∷ []) (ι 2 ⊗ ι 3)                              -- (x - y) / exp y
      (Su.fun₂ (λ x y → Su.map₂ Su.id′ Su.id′ (λ a b → (a - b) / exp b) x y)
        ∘ L.⟨ L.π₁ , L.π₁ ∘ L.π₂ ⟩)
  ∷ activations s fl
  List.++ mkCase s (((ι 2 ⊗ ι 3) ⊗ ι 4) ∷ ι 4 ⊗ ι 2 ∷ ι 2 ∷ []) ((ι 2 ⊗ ι 3) ⊗ ι 2) (Models.denseZ s fl)
  ∷ mkCase s (ι 4 ⊗ ι 2 ∷ ι 2 ⊗ ι 3 ∷ ι 3 ∷ ι 3 ⊗ ι 3 ∷ ι 3 ∷ ι 3 ⊗ ι 2 ∷ ι 2 ∷ ι 2 ⊗ ι 1 ∷ ι 1 ∷ []) (ι 1 ⊗ ι 1) (Models.setNet s fl)
  ∷ mkCase s (GraphModels.S₀ s fl ∷ GraphModels.Ss₀ s fl) (ι 3 ⊗ ι 2) (GraphModels.graphNet s fl)
  ∷ mkCase s (AttnModels.lnShapes s fl) (ι 3 ⊗ ι 4) (AttnModels.layerNorm s fl)
  ∷ mkCase s (AttnModels.attnShapes s fl) (ι 2 ⊗ ι 2) (AttnModels.attention s fl)
  ∷ mkCase s (AttnModels.maskedShapes s fl) (ι 2 ⊗ ι 2) (AttnModels.masked s fl)
  ∷ mkCase s (AttnModels.blockShapes s fl) (ι 2 ⊗ ι 2) (AttnModels.block s fl)
  ∷ []
  where open Su.Float s fl

cases : List Case
cases = concatMap forScalar (f32 ∷ f64 ∷ i32 ∷ i64 ∷ [])
        List.++ forFloat f32 _ List.++ forFloat f64 _

------------------------------------------------------------------------
-- Inputs: element k (row-major) of operand j is (k·(2j+3) + j) mod 11.

value : ℕ → ℕ → ℕ
value j k = (k * (2 * j + 3) + j) %′ 11

-- Row-major enumeration of positions, as lists of coordinates.
coords : List ℕ → List (List ℕ)
coords []       = [] ∷ []
coords (n ∷ ns) = concatMap (λ i → List.map (i ∷_) (coords ns)) (upTo n)

-- Nested dense literal for shape ns, elements f (base + offset).
dense : Scalar → (ℕ → ℕ) → List ℕ → ℕ → String
dense s f []       base = literal s (f base)
dense s f (n ∷ ns) base =
  "[" ++ intersperse ", " (List.map (λ i → dense s f ns (base + i * product ns)) (upTo n)) ++ "]"

------------------------------------------------------------------------
-- MLIR

private
  module E = Emit printLinalg

  name : ℕ → String
  name k = "c" ++ show k

  printer : Scalar → String → String → List String
  printer f32 r e = ("func.call @rt_print_f32(" ++ r ++ ") : (f32) -> ()") ∷ []
  printer f64 r e = ("func.call @rt_print_f64(" ++ r ++ ") : (f64) -> ()") ∷ []
  printer i64 r e = ("func.call @rt_print_i64(" ++ r ++ ") : (i64) -> ()") ∷ []
  printer s   r e = (e ++ " = arith.extsi " ++ r ++ " : " ++ showScalar s ++ " to i64")
                  ∷ ("func.call @rt_print_i64(" ++ e ++ ") : (i64) -> ()") ∷ []

  numbered : ∀ {A : Set} → ℕ → List A → List (ℕ ∧ A)
  numbered k []       = []
  numbered k (a ∷ as) = (k , a) ∷ numbered (suc k) as

  -- Extract and print one output element.
  element : Scalar → String → String → ℕ → List ℕ → List String
  element s r ty e cs =
    case r ++ "_" ++ show e of λ p →
    List.map (λ (d , c) → p ++ "_i" ++ show d ++ " = arith.constant " ++ show c ++ " : index")
             (numbered 0 cs)
    List.++
    (p ++ " = tensor.extract " ++ r ++ "[" ++ intersperse ", " (List.map (λ (d , _) → p ++ "_i" ++ show d) (numbered 0 cs))
       ++ "] : " ++ ty)
    ∷ printer s p (p ++ "_w")

  -- Dense constants for every input: (name, type, definition).
  inputLines : Scalar → ℕ → List (ℕ ∧ Prod) → List (String ∧ String ∧ String)
  inputLines s k [] = []
  inputLines s k ((j , S) ∷ rest) =
    case "%x" ++ show k ++ "_" ++ show j of λ x →
    case showTy (TTy S s) of λ t →
    (x , t , x ++ " = arith.constant dense<" ++ dense s (value j) (dimsᴾ S) 0 ++ "> : " ++ t)
    ∷ inputLines s k rest

  fst₃ snd₃ thd₃ : String ∧ String ∧ String → String
  fst₃ (a , _ , _) = a
  snd₃ (_ , b , _) = b
  thd₃ (_ , _ , c) = c

  callCase : ℕ → Case → List String
  callCase k (mkCase s Ss T _) =
    case inputLines s k (numbered 0 Ss) of λ ins →
    case showTy (TTy T s) of λ tₒ →
    case "%r" ++ show k of λ r →
    List.map thd₃ ins
    List.++
    (r ++ " = func.call @" ++ name k ++ "(" ++ intersperse ", " (List.map fst₃ ins) ++ ") : ("
       ++ intersperse ", " (List.map snd₃ ins) ++ ") -> " ++ tₒ)
    ∷ concatMap (λ (e , cs) → element s r tₒ e cs) (numbered 0 (coords (dimsᴾ T)))

  indent : String → String
  indent l = "  " ++ l

mlir : String
mlir =
  case numbered 0 cases of λ cs →
  E.render (List.map (λ (k , mkCase s Ss T f) → E.code (name k) (Ins Ss s) (Tsr T s) (cseC (emit f))) cs
            List.++ E.rawTop (main cs) ∷ [])
  where
    main : List (ℕ ∧ Case) → String
    main cs = unlines
      ( "func.func private @rt_print_f32(f32)"
      ∷ "func.func private @rt_print_f64(f64)"
      ∷ "func.func private @rt_print_i64(i64)"
      ∷ "func.func @main() -> i32 {"
      ∷ List.map indent (concatMap (λ (k , c) → callCase k c) cs
                         List.++ "%c0 = arith.constant 0 : i32" ∷ "func.return %c0 : i32" ∷ [])
      List.++ "}" ∷ [])

------------------------------------------------------------------------
-- The oracle

open Reference oracle oracleOps using (⟦_⟧; ⟦_⟧ₒ)
open import Semantics.Reference oracle using (Car; fromℕ)

private
  input : ∀ s S → ℕ → P S → Car s
  input s S j p = fromℕ s (value j (toℕ (toFin ⌜ S ⌝ p)))

  inputs : ∀ s Ss → ℕ → ⟦ Ins Ss s ⟧ₒ
  inputs s []       j = lift tt
  inputs s (S ∷ Ss) j = input s S j , inputs s Ss (suc j)

  signed : ℕ → ℕ → String
  signed b r = if r <ᵇ 2 ^ (b ∸ 1) then show r else "-" ++ show (2 ^ b ∸ r)

  showCar : ∀ s → Car s → String
  showCar i1    true  = "1"
  showCar i1    false = "0"
  showCar i32   r     = signed 32 r
  showCar i64   r     = signed 64 r
  showCar index r     = signed 64 r
  showCar f32   x     = Float.show x
  showCar f64   x     = Float.show x

  outputs : Case → List String
  outputs (mkCase s Ss T f) =
    case ⟦ f ⟧ (inputs s Ss 0) of λ r →
    List.map (λ p → showScalar s ++ " " ++ showCar s (r p)) (positions T)

expected : String
expected = unlines (concatMap outputs cases)
