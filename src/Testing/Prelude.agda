{-# OPTIONS --without-K --safe #-}

-- Test harnesses, oracles, and benchmarks.
module Testing.Prelude where

import Testing.Argmax       -- argmax tests (ties, negatives, equal entries)
import Testing.Bench        -- matmul benchmark driver
import Testing.CNN          -- CNN inference tests (small + MNIST)
import Testing.Forward      -- forward-mode AD tests vs finite differences & oracle
import Testing.ForwardBench -- forward-mode AD runtime benchmark (D f vs primal)
import Testing.Grad         -- reverse-mode gradient tests (21 losses + emitted MLIR)
import Testing.IO           -- effectful I/O, loops, stderr, CSV file tests
import Testing.Kernel       -- standalone C-ABI kernels, binio, parFor, benchMatmul
import Testing.Linalg       -- 70 linalg programs (contractions, softmax, conv, pool)
import Testing.MLP          -- MLP inference tests (small + MNIST)
import Testing.Oracle       -- full-signature oracle semantics and memoisation
import Testing.Perm         -- Feistel permutations and data-dependent gather tests
import Testing.RNG          -- PRNG / Box-Muller / statistical smoke tests
import Testing.Random       -- random well-typed scalar/arith program tests
import Testing.Scan         -- bounded differentiable scan (scf.for + tape AD) tests
import Testing.TensorIO     -- tensor CSV round-trip tests
import Testing.Train        -- MLP training tests (SGD / AdamW on MNIST)
import Testing.TrainCNN     -- CNN training tests on MNIST
