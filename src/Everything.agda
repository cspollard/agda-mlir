{-# OPTIONS --without-K --safe #-}

-- Every --safe module; `make check` type-checks this.
module Everything where

import Syntax.Ty
import Syntax.Sig
import Syntax.Free
import Syntax.Free.Category
import Syntax.Free.Universal
import Semantics.Tensor
import Semantics.Reference
import Semantics.Float
import Codegen.Emit
import Signature.Arith
import Signature.Raw
import Examples.Poly
