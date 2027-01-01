{-# OPTIONS --without-K --guardedness #-}

------------------------------------------------------------------------
-- Driver: prints the MLIR for the program named on the command line.
-- The only non-safe module (IO primitives).
--
--   agda-mlir-gen hello | poly | raw
------------------------------------------------------------------------

module Driver.Main where

open import Data.List.Base using (List; []; _∷_)
open import Data.String.Base using (String; unlines)
open import IO using (Main; IO; run; putStr; _>>=_; pure; readFiniteFile)
open import Data.Unit.Polymorphic.Base using (⊤)
open import Data.Product.Base using (_,_; proj₁) renaming (_×_ to _∧_)
open import System.Environment using (getArgs)

open import Syntax.Ty
open import Syntax.Sig using (_⊕_)
open import Codegen.Emit using (_⊕ᴱ_; module Emit)
open import Signature.Arith using (Arith; F32; addf; mulf; constf; printArith)
open import Signature.Raw using (Raw; raw; printRaw)
open import Examples.Poly using (poly)

------------------------------------------------------------------------
-- hello: raw top-level MLIR only.

module A = Emit printArith

hello : String
hello = A.render
  ( A.rawTop "llvm.mlir.global internal constant @hello_str(\"hello\\0A\\00\") : !llvm.array<7 x i8>"
  ∷ A.rawTop "func.func private @rt_puts(!llvm.ptr)"
  ∷ A.rawTop (unlines
      ( "func.func @main() -> i32 {"
      ∷ "  %p = llvm.mlir.addressof @hello_str : !llvm.ptr"
      ∷ "  func.call @rt_puts(%p) : (!llvm.ptr) -> ()"
      ∷ "  %c0 = arith.constant 0 : i32"
      ∷ "  func.return %c0 : i32"
      ∷ "}" ∷ []))
  ∷ [])

------------------------------------------------------------------------
-- Calls a generated function @name : f32 -> f32 on 3.0 and prints it.

mainCalling : String → String
mainCalling name = unlines
  ( "func.func private @rt_print_f32(f32)"
  ∷ "func.func @main() -> i32 {"
  ∷ "  %x = arith.constant 3.0 : f32"
  ∷ ("  %y = func.call @" Data.String.Base.++ name Data.String.Base.++ "(%x) : (f32) -> (f32)")
  ∷ "  func.call @rt_print_f32(%y) : (f32) -> ()"
  ∷ "  %c0 = arith.constant 0 : i32"
  ∷ "  func.return %c0 : i32"
  ∷ "}" ∷ [])

-- poly: a free-category program (Examples.Poly), emitted.
polyProg : String
polyProg = A.render (A.func "poly" F32 F32 poly ∷ A.rawTop (mainCalling "poly") ∷ [])

------------------------------------------------------------------------
-- raw: mixing typed generators with a raw MLIR generator.

module R = Emit (printArith ⊕ᴱ printRaw)
open import Syntax.Free (Arith ⊕ Raw) as P using (_∘_; ⟨_,_⟩; gen; id; !)
open import Data.Sum.Base using (inj₁; inj₂)
open import Syntax.Free.Subst Arith (Arith ⊕ Raw) using (rename)
open import Examples.Poly using (one)

-- x ↦ (x·x via raw MLIR) + 1
rawPoly : F32 P.⇒ F32
rawPoly = gen (inj₁ addf)
        ∘ ⟨ gen (inj₂ (raw "{o0} = arith.mulf {i0}, {i0} : f32"))
          , rename inj₁ one ∘ ! ⟩

rawProg : String
rawProg = R.render (R.func "rawpoly" F32 F32 rawPoly ∷ R.rawTop (mainCalling "rawpoly") ∷ [])

------------------------------------------------------------------------

-- random / expected: random programs and their oracle outputs.
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Show using (readMaybe)
import Testing.Random as Random
import Testing.Linalg as Linalg
import Testing.Bench as Bench
import Testing.IO as IOTest
import Testing.TensorIO as TIOTest
import Testing.MLP as MLP
import Testing.CNN as CNN
import Testing.Argmax as AM
import Testing.Grad as Grad
import Testing.Forward as Forward
import Testing.Train as Train
import Testing.TrainCNN as TrainCNN
import Testing.RNG as RNG
import Testing.Perm as Perm
import Testing.Kernel as Kernel
import Testing.Scan as Scan
import Testing.ForwardBench as FwdBench

usage : String
usage = "// usage: agda-mlir-gen (hello | poly | raw | random N SEED | expected N SEED | linalg | linalg-expected | io | io-expected | tio | tio-expected | mlp | mlp-expected | mnist | cnn | cnn-expected | cnn-mnist | am | am-expected | grad-check | grad | grad-expected | forward-size (primal | forward | reverse) | forward-check | forward-run | forward-expected | train | train-expected | mnist-train | mnist-trained | train-adam | train-adam-expected | train-adamw | train-adamw-expected | mnist-train-adam | train-cnn | train-cnn-expected | mnist-train-cnn | cnn-mnist-trained | rng | rng-expected | rng-stats | perm | perm-expected | perm-big | kernel | kernel-expected | kernel-matmul N | kernel-binio | kernel-parfor | scan | scan-expected | forward-bench N (primal | A | B | C) | forward-bench-names | bench-matmul N REPS)\n"

withNum : (ℕ → String) → Maybe ℕ → String
withNum k (just n) = k n
withNum k _        = usage

withNums : (ℕ → ℕ → String) → Maybe ℕ → Maybe ℕ → String
withNums k (just n) (just s) = k n s
withNums k _        _        = usage

select : List String → String
select ("hello" ∷ _) = hello
select ("poly"  ∷ _) = polyProg
select ("raw"   ∷ _) = rawProg
select ("linalg" ∷ _) = Linalg.mlir
select ("linalg-expected" ∷ _) = Linalg.expected
select ("io" ∷ _) = IOTest.mlir
select ("io-expected" ∷ _) = IOTest.expected
select ("tio" ∷ _) = TIOTest.mlir
select ("tio-expected" ∷ _) = TIOTest.expected
select ("mlp" ∷ _) = MLP.mlir MLP.small
select ("mnist" ∷ _) = MLP.mlir MLP.mnist
select ("cnn" ∷ _) = CNN.mlir CNN.small
select ("am" ∷ _) = AM.mlir
select ("grad-check" ∷ _) = proj₁ Grad.gradCheck Data.String.Base.++ "\n"
select ("grad" ∷ _) = Grad.mlir
select ("forward-check" ∷ _) = proj₁ Forward.forwardCheck Data.String.Base.++ "\n"
select ("forward-run" ∷ _) = Forward.forwardRun
select ("forward-expected" ∷ _) = Forward.forwardExpected
select ("forward-bench-names" ∷ _) = FwdBench.workNames
select ("forward-bench" ∷ n ∷ v ∷ _) = withNum (λ k → FwdBench.benchBy k v usage) (readMaybe 10 n)
select ("forward-size" ∷ "primal" ∷ _) = Forward.primal
select ("forward-size" ∷ "forward" ∷ _) = Forward.forward
select ("forward-size" ∷ "reverse" ∷ _) = Forward.reverse
select ("train" ∷ _) = Train.mlir Train.small
select ("mnist-train" ∷ _) = Train.mlir Train.mnist
select ("train-adam" ∷ _) = Train.mlir Train.smallAdam
select ("train-adamw" ∷ _) = Train.mlir Train.smallAdamW
select ("mnist-train-adam" ∷ _) = Train.mlir Train.mnistAdamW
select ("mnist-trained" ∷ _) = MLP.mlir MLP.mnistTrained
select ("train-cnn" ∷ _) = TrainCNN.mlir TrainCNN.small
select ("mnist-train-cnn" ∷ _) = TrainCNN.mlir TrainCNN.mnist
select ("cnn-mnist-trained" ∷ _) = CNN.mlir CNN.mnistTrained
select ("grad-expected" ∷ _) = Grad.expected
select ("rng" ∷ _) = RNG.mlir
select ("rng-expected" ∷ _) = RNG.expected
select ("rng-stats" ∷ _) = RNG.statsMlir
select ("perm" ∷ _) = Perm.mlir
select ("perm-expected" ∷ _) = Perm.expected
select ("perm-big" ∷ _) = Perm.bigMlir
select ("kernel" ∷ _) = Kernel.mlir
select ("kernel-expected" ∷ _) = Kernel.expected
select ("kernel-matmul" ∷ n ∷ _) = withNum Kernel.benchMatmul (readMaybe 10 n)
select ("kernel-binio" ∷ _) = Kernel.binIOMlir
select ("kernel-parfor" ∷ _) = Kernel.parForMlir
select ("scan" ∷ _) = Scan.mlir
select ("scan-expected" ∷ _) = Scan.expected
select ("cnn-mnist" ∷ _) = CNN.mlir CNN.mnist
select ("bench-matmul" ∷ n ∷ r ∷ _) = withNums Bench.matmul (readMaybe 10 n) (readMaybe 10 r)
select ("random"   ∷ n ∷ s ∷ _) = withNums Random.mlir     (readMaybe 10 n) (readMaybe 10 s)
select ("expected" ∷ n ∷ s ∷ _) = withNums Random.expected (readMaybe 10 n) (readMaybe 10 s)
select _             = usage

-- Reference worlds that start from files on disk: read them first.
readAll : List String → IO (List (String ∧ String))
readAll []       = pure []
readAll (p ∷ ps) = readFiniteFile p >>= λ c → readAll ps >>= λ rest → pure ((p , c) ∷ rest)

act : List String → IO ⊤
act ("mlp-expected" ∷ _) = readAll (MLP.inputs MLP.small) >>= λ fs → putStr (MLP.expectedIn MLP.small fs)
act ("train-expected" ∷ _) = readAll (Train.inputs Train.small) >>= λ fs → putStr (Train.expectedIn Train.small fs)
act ("train-adam-expected" ∷ _) = readAll (Train.inputs Train.smallAdam) >>= λ fs → putStr (Train.expectedIn Train.smallAdam fs)
act ("train-adamw-expected" ∷ _) = readAll (Train.inputs Train.smallAdamW) >>= λ fs → putStr (Train.expectedIn Train.smallAdamW fs)
act ("train-cnn-expected" ∷ _) = readAll (TrainCNN.inputs TrainCNN.small) >>= λ fs → putStr (TrainCNN.expectedIn TrainCNN.small fs)
act ("am-expected" ∷ _) = readAll AM.inputs >>= λ fs → putStr (AM.expectedIn fs)
act ("cnn-expected" ∷ _) = readAll (CNN.inputs CNN.small) >>= λ fs → putStr (CNN.expectedIn CNN.small fs)
act args                 = putStr (select args)

main : Main
main = run (getArgs >>= act)
