{-# OPTIONS --without-K --safe #-}

-- Every --safe module but those of AgdaMLIR.Models; `make check`
-- type-checks both.
module AgdaMLIR.Everything where

import Syntax.Prelude
import Linear.Prelude
import Signature.Prelude
import Surface.Prelude
import Semantics.Prelude
import AD.Prelude
import Codegen.Prelude
import NN.Prelude
import UAT.Prelude
import Examples.Prelude
import Testing.Prelude
