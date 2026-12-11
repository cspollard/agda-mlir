{-# OPTIONS --without-K --safe #-}

-- Every --safe module; `make check` type-checks this.
module Everything where

import Syntax.Ty
import Syntax.Sig
import Syntax.Free
import Syntax.Free.Category
import Syntax.Free.Objects
import Syntax.Free.Universal
import Syntax.Free.Subst
import Semantics.Tensor
import Semantics.Reference
import Semantics.Float
import Codegen.Block
import Codegen.Unfold
import Codegen.Category
import Codegen.Functor
import Codegen.Correct
import Codegen.Emit
import Signature.Arith
import Signature.Raw
import Signature.Defined
import Examples.Poly
import Testing.Random
import Linear.Shape
import Linear.Idx
import Linear.Index
import Linear.Sum.Base
import Linear.Einsum.Base
import Linear.Einsum
import Linear.Prod
import Signature.Real
import Signature.Linalg
import Signature.Linalg.Laws
import Signature.Linalg.Fuse
import Examples.MatMul
import NN.Softmax
import Testing.Linalg
import Linear.Shape.Flat
import Linear.Sum
import Linear.Lin
import Linear.Reindex
import Syntax.Term
import Syntax.Term.Sound
import Surface.Linalg
import Linear.NatDiv
import Linear.Einsum.Spec
import Signature.Linalg.Einsum
import Examples.Einsum
