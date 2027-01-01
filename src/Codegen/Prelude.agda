{-# OPTIONS --without-K --safe #-}

-- Lowering, CSE, block/unfolding, and MLIR emission.
module Codegen.Prelude where

import Codegen.Block    -- SSA basic block representation
import Codegen.CSE      -- common-subexpression elimination on SSA blocks (cseC-sound)
import Codegen.Category -- categorical structure of SSA codegen
import Codegen.Correct  -- codegen correctness theorem
import Codegen.Emit     -- MLIR text emitter (TopDecl, @main, C-ABI kernel)
import Codegen.Functor  -- codegen as a functor from the free cartesian category
import Codegen.Prog     -- imperative/parallel lowering (scf.for/forall/if/while, rt_*)
import Codegen.Unfold   -- unfolding cartesian terms into SSA blocks
