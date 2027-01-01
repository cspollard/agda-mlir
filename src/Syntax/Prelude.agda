{-# OPTIONS --without-K --safe #-}

-- Categorical DSL, free/linear syntax, and effectful program syntax.
module Syntax.Prelude where

import Syntax.DecEq
import Syntax.Free
import Syntax.Free.Category
import Syntax.Free.Core
import Syntax.Free.DecEq
import Syntax.Free.Objects
import Syntax.Free.Quotient
import Syntax.Free.Relation
import Syntax.Free.Rewrite
import Syntax.Free.Subst
import Syntax.Free.Universal
import Syntax.Lin.Category
import Syntax.Lin.CategoryOp
import Syntax.Lin.Core
import Syntax.Lin.Dagger
import Syntax.Lin.Model
import Syntax.Lin.Obj
import Syntax.Lin.Quotient
import Syntax.Lin.Simplify
import Syntax.Lin.Space
import Syntax.Lin.Subst
import Syntax.Lin.SubstSem
import Syntax.Prog
import Syntax.Prog.FreeMonad
import Syntax.Prog.Term
import Syntax.Prog.Term.Sound
import Syntax.Sig
import Syntax.Term
import Syntax.Term.Sound
import Syntax.Ty
