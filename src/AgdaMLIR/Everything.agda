{-# OPTIONS --without-K --safe #-}

-- Every --safe module but those of AgdaMLIR.Models; `make check`
-- type-checks both.
module AgdaMLIR.Everything where

import Syntax.Prelude     -- categorical DSL, free/linear syntax, effectful Prog
import Linear.Prelude     -- shapes, indices, sums/products, einsum, linear maps
import Signature.Prelude  -- primitive signatures, linalg ops, fusion, theory
import Surface.Prelude    -- named-variable surface DSL for bodies and tensors
import Semantics.Prelude  -- reference, tensor, float, I/O, and real models
import AD.Prelude         -- forward/reverse CHAD AD, linear fibre, derivatives
import Codegen.Prelude    -- lowering, CSE, block/unfolding, MLIR emission
import NN.Prelude         -- layers, architectures, losses, optimisers, loops
import UAT.Prelude        -- universal approximation theorem links to agda-nn
import Examples.Prelude   -- example programs (polynomials, matmul, einsum)
import Testing.Prelude    -- test harnesses, oracles, and benchmarks
