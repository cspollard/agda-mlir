{-# OPTIONS --without-K --safe #-}

-- Lowering, CSE, block/unfolding, and MLIR emission.
module Codegen.Prelude where

import Codegen.Block
import Codegen.CSE
import Codegen.Category
import Codegen.Correct
import Codegen.Emit
import Codegen.Functor
import Codegen.Prog
import Codegen.Unfold
