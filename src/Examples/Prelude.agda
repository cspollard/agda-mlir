{-# OPTIONS --without-K --safe #-}

-- Example programs (polynomials, matmul, einsum).
module Examples.Prelude where

import Examples.Einsum -- einsum spec checks, shape/index-map computations
import Examples.MatMul -- matmul as a contraction and composition in Lin
import Examples.Poly   -- scalar polynomial smoke-test example
