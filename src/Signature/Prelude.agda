{-# OPTIONS --without-K --safe #-}

-- Primitive signatures, linalg operations, fusion laws, and theory.
module Signature.Prelude where

import Signature.Arith               -- semiring scalar ops (add, mul, zero, one)
import Signature.Cmp                 -- comparisons (lt) and casts (index, ext/trunc, int↔float)
import Signature.DecEq               -- decidable equality for Arith, Real, Body, and sums
import Signature.Defined             -- well-definedness conditions on signature operations
import Signature.Full                -- full tensor signature (Body ⊕ Cmp) ⊕ (Linalg ⊕ Iota)
import Signature.Full.Theory         -- equational theory of the full tensor signature
import Signature.Iota                -- iota, scalarᵀ, gather, scatterAdd, slice, pad, concat, reshape
import Signature.Linalg              -- linalg.generic (map, reduce, mapReduce, scatterᵃ)
import Signature.Linalg.Conv         -- conv1d, conv2d, sumPool2d, maxPool2d with entry laws
import Signature.Linalg.DecEq        -- decidable equality of linalg generators
import Signature.Linalg.Einsum       -- einsumˢ / einsum as single mapReduce operations
import Signature.Linalg.Fuse         -- proven reduce ∘ map → mapReduce fusion pass
import Signature.Linalg.Laws         -- fusion and reduction laws over semirings
import Signature.Linalg.MapFuse      -- map-into-map fusion pass (mfuse-sound)
import Signature.Linalg.MapFuse.Base -- core helpers for map-into-map fusion
import Signature.Linalg.Named        -- matmul, matvec, transpose, dot, outer, trace
import Signature.Linalg.Pointwise    -- entrywise equality _≋_ in the linalg reference model
import Signature.Linalg.Theory       -- categorical equational theory of Linalg
import Signature.Linalg.Theory.Sound -- soundness of Linalg theory in reference models
import Signature.Raw                 -- raw MLIR escape-hatch signature
import Signature.Real                -- float/math.* ops (sub, div, exp, log, erf, ...) and bit ops
import Signature.Scan                -- stratified bounded scan n signature over Full (Σˢ)
