{-# OPTIONS --without-K --safe #-}

-- Categorical DSL, free/linear syntax, and effectful program syntax.
module Syntax.Prelude where

import Syntax.DecEq            -- decidable equality & UIP for Scalar, Prod, Ty, Obj
import Syntax.Free             -- free cartesian category interface and re-exports
import Syntax.Free.Category    -- CartesianCategory instance for free morphisms
import Syntax.Free.Core        -- raw free cartesian terms
import Syntax.Free.DecEq       -- sound syntactic equality of free morphisms
import Syntax.Free.Objects     -- object products and projections
import Syntax.Free.Quotient    -- equational theory (_≈_) of free cartesian categories
import Syntax.Free.Relation    -- logical relations over free cartesian terms
import Syntax.Free.Rewrite     -- normalising rewrites on free morphisms
import Syntax.Free.Subst       -- simultaneous substitution for free terms
import Syntax.Free.Universal   -- universal property (fold / interpretation functor)
import Syntax.Lin.Category     -- Σ_C L: pairs (f , f′) as a CartesianCategory
import Syntax.Lin.CategoryOp   -- opposite / transpose structure on Σ_C L
import Syntax.Lin.Core         -- raw linear fibre terms (0ˡ, +ˡ, lgen, projections)
import Syntax.Lin.Dagger       -- dagger (_ᵀ) from per-generator transposes
import Syntax.Lin.Model        -- Sets model, transpose theorem, per-gen domains
import Syntax.Lin.Obj          -- linear fibre objects (𝟘, ⌈ b ⌉, ⊕)
import Syntax.Lin.Quotient     -- equational theory (_≈ˡ_) of the linear fibre
import Syntax.Lin.Simplify     -- simplifying dagger (_ᵀˢ) and fusion rewrites
import Syntax.Lin.Space        -- linear space structure on fibre objects
import Syntax.Lin.Subst        -- reindexing / substitution of linear fibre terms
import Syntax.Lin.SubstSem     -- semantics of linear fibre substitution
import Syntax.Prog             -- effectful programs Prog H Γ B (for, while, parFor, I/O)
import Syntax.Prog.FreeMonad   -- bridge theorem: first-order Prog ≅ Cmds H ⋆ Ret B
import Syntax.Prog.Term        -- named-variable do-notation front end (Pg H Γ B)
import Syntax.Prog.Term.Sound  -- soundness of compileᴾ against evalᴾ
import Syntax.Sig              -- open sum of typed signatures
import Syntax.Term             -- named-variable front end for pure terms (compile)
import Syntax.Term.Sound       -- soundness of compile against eval in Sets
import Syntax.Ty               -- scalar and tensor types (Scalar, Prod, Ty)
