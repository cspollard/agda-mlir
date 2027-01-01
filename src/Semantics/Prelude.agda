{-# OPTIONS --without-K --safe #-}

-- Reference, tensor, float, I/O, and abstract real semantics.
module Semantics.Prelude where

import Semantics.Float        -- IEEE Float oracle operations (RealOps, CmpOps)
import Semantics.IO           -- meta-level free-monad IO container, World, and run handler
import Semantics.Lawful       -- LawfulMax, LawfulReal, LawfulDeriv, LawfulTies
import Semantics.Model.Reals  -- abstract ordered Heyting field model (agda-reals)
import Semantics.Prog         -- reference semantics ⟦_⟧ᴾ and execIn for Prog
import Semantics.Reference    -- reference semantics of the pure tensor DSL
import Semantics.Tensor       -- flat row-major tensor representation and indexing
