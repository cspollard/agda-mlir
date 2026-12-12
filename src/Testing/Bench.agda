{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Benchmark programs: the emitted matmul (Signature.Linalg.Named at a
-- size n chosen when the program is generated) with a timing harness.
--
--   A[i][j] = (7i + 3j + 1) mod 11,   B[j][k] = (5j + 2k + 1) mod 13
--
-- are small integers, so every f32 entry of A·B is exact (n ≤ 1024)
-- and is checked against NumPy (test/bench.sh).  The harness warms up,
-- times `reps` calls with rt_clock, and prints: seconds per call, then
-- C[0][0], C[n-1][n-1] and C[n/2][n/3].
------------------------------------------------------------------------

module Testing.Bench where

open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; _∸_)
open import Data.Nat.Show using (show)
open import Data.String.Base using (String; _++_; unlines)
open import Linear.NatDiv using (_/′_)

open import Syntax.Ty
open import Linear.Index using (ι; _⊗_)
open import Signature.Linalg using (Ins; Tsr; printLinalg)
import Signature.Linalg.Named as N
open import Syntax.Free Signature.Linalg.Linalg using (gen)
open import Codegen.Emit using (module Emit)
open import Codegen.Functor Signature.Linalg.Linalg using (emit)
open import Signature.Linalg.DecEq using (eqLinalg)
open import Codegen.CSE Signature.Linalg.Linalg eqLinalg using (cseC)

private
  module E = Emit printLinalg

  ty : ℕ → String
  ty n = "tensor<" ++ show n ++ "x" ++ show n ++ "xf32>"

  -- A generic filling an n × n tensor with (a·i + b·j + 1) mod m.
  initFn : String → ℕ → ℕ → ℕ → ℕ → String
  initFn name n a b m = unlines
    ( ("func.func @" ++ name ++ "() -> " ++ ty n ++ " {")
    ∷ ("  %e = tensor.empty() : " ++ ty n)
    ∷ ("  %r = linalg.generic {indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>], "
       ++ "iterator_types = [\"parallel\", \"parallel\"]} outs(%e : " ++ ty n ++ ") {")
    ∷ "  ^bb0(%o: f32):"
    ∷ "    %i = linalg.index 0 : index"
    ∷ "    %j = linalg.index 1 : index"
    ∷ ("    %ca = arith.constant " ++ show a ++ " : index")
    ∷ ("    %cb = arith.constant " ++ show b ++ " : index")
    ∷ "    %c1 = arith.constant 1 : index"
    ∷ ("    %cm = arith.constant " ++ show m ++ " : index")
    ∷ "    %x = arith.muli %i, %ca : index"
    ∷ "    %y = arith.muli %j, %cb : index"
    ∷ "    %s = arith.addi %x, %y : index"
    ∷ "    %t = arith.addi %s, %c1 : index"
    ∷ "    %v = arith.remui %t, %cm : index"
    ∷ "    %w = arith.index_cast %v : index to i64"
    ∷ "    %f = arith.uitofp %w : i64 to f32"
    ∷ "    linalg.yield %f : f32"
    ∷ ("  } -> " ++ ty n)
    ∷ ("  func.return %r : " ++ ty n)
    ∷ "}"
    ∷ [])

  harness : ℕ → ℕ → String
  harness n reps = unlines
    ( "func.func private @rt_print_f32(f32)"
    ∷ "func.func private @rt_print_f64(f64)"
    ∷ "func.func private @rt_clock() -> f64"
    ∷ initFn "initA" n 7 3 11
    ∷ initFn "initB" n 5 2 13
    ∷ "func.func @main() -> i32 {"
    ∷ ("  %a = func.call @initA() : () -> " ++ ty n)
    ∷ ("  %b = func.call @initB() : () -> " ++ ty n)
    ∷ "  %c0 = arith.constant 0 : index"
    ∷ "  %c1 = arith.constant 1 : index"
    ∷ ("  %cr = arith.constant " ++ show reps ++ " : index")
    ∷ "  %z = arith.constant 0.0 : f32"
    ∷ ("  %w = func.call @matmul(%a, %b) : (" ++ ty n ++ ", " ++ ty n ++ ") -> " ++ ty n)
    ∷ "  %t0 = func.call @rt_clock() : () -> f64"
    ∷ "  %acc = scf.for %it = %c0 to %cr step %c1 iter_args(%s = %z) -> (f32) {"
    ∷ ("    %c = func.call @matmul(%a, %b) : (" ++ ty n ++ ", " ++ ty n ++ ") -> " ++ ty n)
    ∷ ("    %e = tensor.extract %c[%c0, %c0] : " ++ ty n)
    ∷ "    %s2 = arith.addf %s, %e : f32"
    ∷ "    scf.yield %s2 : f32"
    ∷ "  }"
    ∷ "  %t1 = func.call @rt_clock() : () -> f64"
    ∷ "  %dt = arith.subf %t1, %t0 : f64"
    ∷ ("  %cn = arith.constant " ++ show reps ++ ".0 : f64")
    ∷ "  %per = arith.divf %dt, %cn : f64"
    ∷ "  func.call @rt_print_f64(%per) : (f64) -> ()"
    ∷ ("  %cl = arith.constant " ++ show (n ∸ 1) ++ " : index")
    ∷ ("  %ch = arith.constant " ++ show (n /′ 2) ++ " : index")
    ∷ ("  %ct = arith.constant " ++ show (n /′ 3) ++ " : index")
    ∷ ("  %e0 = tensor.extract %w[%c0, %c0] : " ++ ty n)
    ∷ ("  %e1 = tensor.extract %w[%cl, %cl] : " ++ ty n)
    ∷ ("  %e2 = tensor.extract %w[%ch, %ct] : " ++ ty n)
    ∷ "  func.call @rt_print_f32(%e0) : (f32) -> ()"
    ∷ "  func.call @rt_print_f32(%e1) : (f32) -> ()"
    ∷ "  func.call @rt_print_f32(%e2) : (f32) -> ()"
    ∷ "  %r0 = arith.constant 0 : i32"
    ∷ "  func.return %r0 : i32"
    ∷ "}"
    ∷ [])

matmul : ℕ → ℕ → String
matmul n reps =
  E.render ( E.code "matmul" (Ins (ι n ⊗ ι n ∷ ι n ⊗ ι n ∷ []) f32) (Tsr (ι n ⊗ ι n) f32)
               (cseC (emit (gen (N.matmul f32 n n n))))
           ∷ E.rawTop (harness n reps)
           ∷ [])
