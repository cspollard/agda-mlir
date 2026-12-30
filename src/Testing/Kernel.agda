{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Standalone C-ABI kernel tests (Codegen.Emit.TopDecl.kernel /
-- kernelCode): emits pure MLIR modules with `llvm.emit_c_interface`,
-- with no `@main` and no `rt_*` runtime dependencies.
--
-- Kernels in `mlir`:
--   matmul_f32     : (4×3 f32, 3×5 f32) -> 4×5 f32
--   softmax_f64    : 3×4 f64 -> 3×4 f64
--   dense_relu_f32 : (4×3 f32, 3×5 f32, 5 f32) -> 4×5 f32
--   grad_matmul_f64: (3×4 f64, 4×2 f64) -> (3×4 f64, 4×2 f64)
--                    (multi-output reverse-mode gradient via AD.Select.grad)
--
-- `expected` prints the float-oracle outputs for deterministic inputs
-- matching `test/kernel_test.py`.
-- `benchMatmul n` emits a standalone n×n f32 matmul kernel for C-ABI
-- and parallel-pipeline benchmarking.
------------------------------------------------------------------------

module Testing.Kernel where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Float.Base as Fl using (Float)
open import Data.List.Base as List using (List; []; _∷_; _++_; allFin; concatMap)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Linear.NatDiv using (_%′_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.String.Base using (String; unlines; intersperse) renaming (_++_ to _<>_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Level using (lift)

open import Syntax.Ty
open import Linear.Prod using (P; ⌜_⌝)
open import Linear.Shape using (size)
open import Linear.Shape.Flat using (fromFin)
open import Linear.Index using (𝟏; ι; _⊗_; unit; π₁ⁱ)
open import Signature.Arith using (const)
open import Signature.Real using (Body)
open import Signature.Linalg using (Linalg; Ins; Tsr; reduce; sumᶜ; map; [])
import Signature.Linalg.Named as N
open import Signature.Full using (Σ; printΣ; eqΣ)
import Syntax.Free Body as B
import Syntax.Free Linalg as L
import Syntax.Free Σ as F
import Syntax.Free.Subst Linalg Σ as SubL
open import NN.MLP using (Batch; Dense; denseᵗ; relu)
open import NN.Softmax using (softmax)
open import Surface.Linalg using (fun₂)
open import AD.Select using (grad)
open import Codegen.Emit using (module Emit)
open import Codegen.Functor Σ using (emit)
open import Codegen.CSE Σ eqΣ using (cseC)
open import Testing.Oracle using (⟦_⟧ᴳ)
open import Semantics.Float using (oracle)
open import Semantics.Reference oracle using (RefCC; ⟦_⟧ᵀ)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)

private
  module E = Emit printΣ
  open Interpret ⟦_⟧ᴳ using (⟦_⟧)

  liftL : ∀ {A B} → A L.⇒ B → A F.⇒ B
  liftL = SubL.⟪ (λ g → F.gen (inj₂ (inj₁ g))) ⟫

  ----------------------------------------------------------------------
  -- Kernels

  -- 1. f32 matmul: (4×3, 3×5) -> 4×5
  A₁ B₁ : Obj
  A₁ = Tsr (ι 4 ⊗ ι 3) f32 × Tsr (ι 3 ⊗ ι 5) f32
  B₁ = Tsr (ι 4 ⊗ ι 5) f32

  mmF : A₁ F.⇒ B₁
  mmF = liftL (L.gen (N.matmul f32 4 3 5) L.∘ L.⟨ L.π₁ , L.⟨ L.π₂ , L.! ⟩ ⟩)

  -- 2. f64 row softmax: 3×4 -> 3×4
  A₂ : Obj
  A₂ = Tsr (ι 3 ⊗ ι 4) f64

  smF : A₂ F.⇒ A₂
  smF = liftL (softmax f64 tt (π₁ⁱ {ι 3} {ι 4}) tt)

  -- 3. f32 dense + bias + ReLU: (4×3, (3×5, 5)) -> 4×5
  A₃ B₃ : Obj
  A₃ = Batch 4 3 f32 × Dense 3 5 f32
  B₃ = Batch 4 5 f32

  denseReluF : A₃ F.⇒ B₃
  denseReluF = liftL (fun₂ (λ x p → relu {fl = tt} (denseᵗ x p)))

  -- 4. f64 reverse-mode gradient of sum(matmul(A, B)): (3×4, 4×2) -> (3×4, 4×2)
  A₄ : Obj
  A₄ = Tsr (ι 3 ⊗ ι 4) f64 × Tsr (ι 4 ⊗ ι 2) f64

  sumMM : A₄ F.⇒ Tsr 𝟏 f64
  sumMM = liftL (L.gen (reduce f64 sumᶜ (unit {ι 3 ⊗ ι 2}))
                 L.∘ L.gen (N.matmul f64 3 4 2)
                 L.∘ L.⟨ L.π₁ , L.⟨ L.π₂ , L.! ⟩ ⟩)

  oneF64 : 𝟙 F.⇒ Tsr 𝟏 f64
  oneF64 = F.gen (inj₂ (inj₁ (map f64 [] (B.gen (inj₁ (const f64 1))))))

  gradMM : A₄ F.⇒ A₄
  gradMM = pick (grad oneF64 sumMM)
    where
      pick : Maybe (A₄ F.⇒ A₄) → A₄ F.⇒ A₄
      pick (just g) = g
      pick nothing  = F.id

  ----------------------------------------------------------------------
  -- Deterministic inputs (matching test/kernel_test.py)

  -- Signed small values in (-5, 6): (k * a + b) mod 11 - 5
  val : ℕ → ℕ → ℕ → Float
  val a b k = Fl.fromℕ ((k * a + b) %′ 11) Fl.- Fl.fromℕ 5

  mk2 : ∀ m n → ℕ → ℕ → P (ι m ⊗ ι n) → Float
  mk2 m n a b (i , j) = val a b (toℕ i * n + toℕ j)

  mk1 : ∀ n → ℕ → ℕ → P (ι n) → Float
  mk1 n a b i = val a b (toℕ i)

  showT : ∀ {S} → (P S → Float) → String
  showT {S} t =
    intersperse " " (List.map (λ k → Fl.show (t (fromFin ⌜ S ⌝ k))) (allFin (size ⌜ S ⌝)))

mlir : String
mlir = E.render
  ( E.kernelCode "matmul_f32"      A₁ B₁ (cseC (emit mmF))
  ∷ E.kernelCode "softmax_f64"     A₂ A₂ (cseC (emit smF))
  ∷ E.kernelCode "dense_relu_f32"  A₃ B₃ (cseC (emit denseReluF))
  ∷ E.kernelCode "grad_matmul_f64" A₄ A₄ (cseC (emit gradMM))
  ∷ [])

expected : String
expected = unlines
  ( ("matmul_f32 " <> showT (⟦ mmF ⟧ (mk2 4 3 3 1 , mk2 3 5 5 2)))
  ∷ ("softmax_f64 " <> showT (⟦ smF ⟧ (mk2 3 4 2 3)))
  ∷ ("dense_relu_f32 " <> showT (⟦ denseReluF ⟧ (mk2 4 3 3 1 , (mk2 3 5 5 2 , mk1 5 7 1))))
  ∷ ("grad_matmul_f64_0 " <> showT (proj₁ (⟦ gradMM ⟧ (mk2 3 4 3 1 , mk2 4 2 5 2))))
  ∷ ("grad_matmul_f64_1 " <> showT (proj₂ (⟦ gradMM ⟧ (mk2 3 4 3 1 , mk2 4 2 5 2))))
  ∷ []) <> "\n"

-- Standalone n×n f32 matmul C-ABI kernel for benchmarking.
benchMatmul : ℕ → String
benchMatmul n =
  E.render
    ( E.kernelCode "matmul"
        (Tsr (ι n ⊗ ι n) f32 × Tsr (ι n ⊗ ι n) f32)
        (Tsr (ι n ⊗ ι n) f32)
        (cseC (emit (liftL (L.gen (N.matmul f32 n n n) L.∘ L.⟨ L.π₁ , L.⟨ L.π₂ , L.! ⟩ ⟩))))
    ∷ [])
