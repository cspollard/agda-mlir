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
open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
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
open import Signature.Cmp using (cast)
open import Signature.Real using (Body)
open import Signature.Linalg using (Linalg; Ins; Tsr; reduce; sumᶜ; map; [])
import Signature.Linalg.Named as N
open import Signature.Iota using (iota; uitofpᵀ; scalarᵀ; gather; scatterAdd; slice; pad; concat; reshape)
open import Signature.Full using (Σ; printΣ; eqΣ)
import Syntax.Free Body as B
import Syntax.Free Linalg as L
import Syntax.Free Σ as F
import Syntax.Free.Subst Linalg Σ as SubL
open import NN.MLP using (Batch; Dense; denseᵗ; relu)
open import NN.Softmax using (softmax)
open import Surface.Linalg using (fun₁; fun₂; map₁; map₂; id′)
import Linear.Index.Affine as Aff
import Surface.Derived as Sd
open import AD.Select using (grad)
open import Codegen.Emit using (module Emit)
open import Codegen.Functor Σ using (emit)
open import Codegen.CSE Σ eqΣ using (cseC)
open import Testing.Oracle using (⟦_⟧ᴳ)
open import Semantics.Float using (oracle; oracleCmp)
open import Semantics.Reference oracle using (RefCC; ⟦_⟧ᵀ)
open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (⟦_⟧ₒ; module Interpret)
open import Syntax.Prog Σ using (Prog; ret; withFile; write; read; writeBinTᴾ; readBinTᴾ; printTᴾ; stdout; parFor; _>>=ᴾ_; _⨾_; pre)
open import Codegen.Prog printΣ eqΣ using (program)
open import Data.Fin.Base using (zero)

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

  -- 5. Phase 2 math.* ops (tanh, log1p, expm1, absf, erf, floor, ceil, powf, atan2, gelu) + AD
  A₅ : Obj
  A₅ = Tsr (ι 4) f64 × Tsr (ι 4) f64

  mathOpsF : A₅ F.⇒ Tsr (ι 4) f64
  mathOpsF = liftL (fun₂ λ x y →
    map₂ id′ id′ (λ a b →
      let open Surface.Linalg using (_+_; _*_; lit)
          open Surface.Linalg.Float f64 tt in
      tanh a + log1p (absf a) + expm1 (a / lit 4) + erf a
      + floor a + ceil b + powf (absf a + lit 1) (b / lit 4)
      + atan2 a (absf b + lit 1) + Sd.gelu f64 tt a) x y)

  smoothMathLoss : A₅ F.⇒ Tsr 𝟏 f64
  smoothMathLoss = liftL (L.gen (reduce f64 sumᶜ (unit {ι 4})) L.∘
    fun₂ λ x y →
      map₂ id′ id′ (λ a b →
        let open Surface.Linalg using (_+_; _*_; lit)
            open Surface.Linalg.Float f64 tt in
        tanh a + log1p (a * a) + expm1 (a / lit 4) + erf a
        + powf (a * a + lit 1) (b / lit 4)
        + atan2 a (b * b + lit 1)) x y)

  gradMath : A₅ F.⇒ A₅
  gradMath = pick (grad oneF64 smoothMathLoss)
    where
      pick : Maybe (A₅ F.⇒ A₅) → A₅ F.⇒ A₅
      pick (just g) = g
      pick nothing  = F.id

  -- 6. Phase 2 gather + reverse-mode AD through gather (emits scatterAdd!)
  A₆ : Obj
  A₆ = Tsr (ι 4 ⊗ ι 2) f64 × Tsr (ι 5) i32

  gatherSum : A₆ F.⇒ Tsr 𝟏 f64
  gatherSum =
    liftL (L.gen (reduce f64 sumᶜ (unit {ι 5 ⊗ ι 2})))
    F.∘ F.gen (inj₂ (inj₂ (gather f64 i32 3 (ι 5) (ι 2) {tt})))

  gradGather : A₆ F.⇒ A₆
  gradGather = pick (grad oneF64 gatherSum)
    where
      pick : Maybe (A₆ F.⇒ A₆) → A₆ F.⇒ A₆
      pick (just g) = g
      pick nothing  = F.id

  -- 7. Phase 2 structural ops (pad, slice, concat, reshape) + reverse-mode AD
  A₇ : Obj
  A₇ = Tsr (ι 2 ⊗ ι 3) f64 × Tsr (ι 2 ⊗ ι 3) f64

  structLoss : A₇ F.⇒ Tsr 𝟏 f64
  structLoss =
    liftL (L.gen (reduce f64 sumᶜ (unit {ι 3 ⊗ ι 4})))
    F.∘ F.gen (inj₂ (inj₂ (reshape f64 (ι 4 ⊗ ι 3) (ι 3 ⊗ ι 4) {tt})))
    F.∘ F.gen (inj₂ (inj₂ (slice f64 1 4 1 (ι 3))))
    F.∘ F.gen (inj₂ (inj₂ (pad f64 1 4 1 (ι 3))))
    F.∘ F.gen (inj₂ (inj₂ (concat f64 2 2 (ι 3))))

  gradStruct : A₇ F.⇒ A₇
  gradStruct = pick (grad oneF64 structLoss)
    where
      pick : Maybe (A₇ F.⇒ A₇) → A₇ F.⇒ A₇
      pick (just g) = g
      pick nothing  = F.id

  ----------------------------------------------------------------------
  -- Deterministic inputs (matching test/kernel_test.py)

  -- Signed small values in (-5, 6): (k * a + b) mod 11 - 5
  val : ℕ → ℕ → ℕ → Float
  val a b k = Fl.fromℕ ((k *ₙ a +ₙ b) %′ 11) Fl.- Fl.fromℕ 5

  mk2 : ∀ m n → ℕ → ℕ → P (ι m ⊗ ι n) → Float
  mk2 m n a b (i , j) = val a b (toℕ i *ₙ n +ₙ toℕ j)

  mk1 : ∀ n → ℕ → ℕ → P (ι n) → Float
  mk1 n a b i = val a b (toℕ i)

  mkIdx : P (ι 5) → ℕ
  mkIdx i = (toℕ i *ₙ 3 +ₙ 1) %′ 4

  showT : ∀ {S} → (P S → Float) → String
  showT {S} t =
    intersperse " " (List.map (λ k → Fl.show (t (fromFin ⌜ S ⌝ k))) (allFin (size ⌜ S ⌝)))

mlir : String
mlir = E.render
  ( E.kernelCode "matmul_f32"      A₁ B₁ (cseC (emit mmF))
  ∷ E.kernelCode "softmax_f64"     A₂ A₂ (cseC (emit smF))
  ∷ E.kernelCode "dense_relu_f32"  A₃ B₃ (cseC (emit denseReluF))
  ∷ E.kernelCode "grad_matmul_f64" A₄ A₄ (cseC (emit gradMM))
  ∷ E.kernelCode "math_ops_f64"    A₅ (Tsr (ι 4) f64) (cseC (emit mathOpsF))
  ∷ E.kernelCode "grad_math_f64"   A₅ A₅ (cseC (emit gradMath))
  ∷ E.kernelCode "grad_gather_f64" A₆ A₆ (cseC (emit gradGather))
  ∷ E.kernelCode "grad_struct_f64" A₇ A₇ (cseC (emit gradStruct))
  ∷ [])

expected : String
expected = unlines
  ( ("matmul_f32 " <> showT (⟦ mmF ⟧ (mk2 4 3 3 1 , mk2 3 5 5 2)))
  ∷ ("softmax_f64 " <> showT (⟦ smF ⟧ (mk2 3 4 2 3)))
  ∷ ("dense_relu_f32 " <> showT (⟦ denseReluF ⟧ (mk2 4 3 3 1 , (mk2 3 5 5 2 , mk1 5 7 1))))
  ∷ ("grad_matmul_f64_0 " <> showT (proj₁ (⟦ gradMM ⟧ (mk2 3 4 3 1 , mk2 4 2 5 2))))
  ∷ ("grad_matmul_f64_1 " <> showT (proj₂ (⟦ gradMM ⟧ (mk2 3 4 3 1 , mk2 4 2 5 2))))
  ∷ ("math_ops_f64 " <> showT (⟦ mathOpsF ⟧ (mk1 4 3 1 , mk1 4 5 2)))
  ∷ ("grad_math_f64_0 " <> showT (proj₁ (⟦ gradMath ⟧ (mk1 4 3 1 , mk1 4 5 2))))
  ∷ ("grad_math_f64_1 " <> showT (proj₂ (⟦ gradMath ⟧ (mk1 4 3 1 , mk1 4 5 2))))
  ∷ ("grad_gather_f64_0 " <> showT (proj₁ (⟦ gradGather ⟧ (mk2 4 2 3 1 , mkIdx))))
  ∷ ("grad_struct_f64_0 " <> showT (proj₁ (⟦ gradStruct ⟧ (mk2 2 3 3 1 , mk2 2 3 5 2))))
  ∷ ("grad_struct_f64_1 " <> showT (proj₂ (⟦ gradStruct ⟧ (mk2 2 3 3 1 , mk2 2 3 5 2))))
  ∷ []) <> "\n"

-- Phase 2 binary tensor I/O round-trip program: writes a 2x3 f32 tensor
-- to build/binio.bin, reads it back, and prints it to stdout.
binIOMlir : String
binIOMlir = program
  ( withFile "build/binio.bin" write
      (writeBinTᴾ zero (ι 2 ⊗ ι 3) f32 (F.gen (inj₂ (inj₂ (reshape f32 (ι 6) (ι 2 ⊗ ι 3) {tt}))) F.∘ F.gen (inj₂ (inj₂ (iota f32 6)))))
      (pre F.π₁
        (withFile "build/binio.bin" read
          (readBinTᴾ zero (ι 2 ⊗ ι 3) f32 >>=ᴾ printTᴾ stdout (ι 2 ⊗ ι 3) f32 F.π₂)
          (ret (F.gen (inj₁ (inj₁ (inj₁ (const i32 0)))) F.∘ F.!)))) )

-- Phase 3 parFor (scf.forall) program: computes a 4x3 f64 tensor where
-- row i is [i, i+1, i+2] in parallel, then prints it to stdout.
parForMlir : String
parForMlir = program
  ( parFor 4 (ι 3) f64 row
      (printTᴾ stdout (ι 4 ⊗ ι 3) f64 F.π₂
       ⨾ ret (F.gen (inj₁ (inj₁ (inj₁ (const i32 0)))) F.∘ F.!)) )
  where
    iF64 : (𝟙 × ‵ scalar index) F.⇒ Tsr 𝟏 f64
    iF64 = F.gen (inj₂ (inj₂ (uitofpᵀ i32 f64 𝟏)))
           F.∘ F.gen (inj₂ (inj₂ (scalarᵀ i32)))
           F.∘ F.gen (inj₁ (inj₂ (cast index i32)))
           F.∘ F.π₂

    addRow : (Tsr 𝟏 f64 × Tsr (ι 3) f64) F.⇒ Tsr (ι 3) f64
    addRow = liftL (fun₂ λ a b →
      map₂ (Aff.unit {ι 3}) id′ (λ x y → let open Surface.Linalg using (_+_) in x + y) a b)

    row : (𝟙 × ‵ scalar index) F.⇒ Tsr (ι 3) f64
    row = addRow F.∘ F.⟨ iF64 , F.gen (inj₂ (inj₂ (iota f64 3))) F.∘ F.! ⟩

-- Standalone n×n f32 matmul C-ABI kernel for benchmarking.
benchMatmul : ℕ → String
benchMatmul n =
  E.render
    ( E.kernelCode "matmul"
        (Tsr (ι n ⊗ ι n) f32 × Tsr (ι n ⊗ ι n) f32)
        (Tsr (ι n ⊗ ι n) f32)
        (cseC (emit (liftL (L.gen (N.matmul f32 n n n) L.∘ L.⟨ L.π₁ , L.⟨ L.π₂ , L.! ⟩ ⟩))))
    ∷ [])
