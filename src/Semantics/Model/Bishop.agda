{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The lawful model (Semantics.Model.Reals) on Bishop's reals, from
-- agda-reals' field, lattice, exp, log, √, sin and cos, assuming only
-- that their < is decidable: the assumptions of the gradient theorems
-- are satisfiable.  `Gradient.compiled-gradient` is the end-to-end
-- theorem (AD.Full.EndToEnd) there.
------------------------------------------------------------------------

open import Data.Real.Bishop.Base using (ℝ; _<_)
open import Relation.Binary.Definitions using (Decidable)

module Semantics.Model.Bishop (_<?_ : Decidable _<_) where

open import Data.Real.Bishop.Instances
  using (isOrderedHeytingField; isPseudoOrderedLattice; isArchimedean; isSqrt; isTrig)
import Reals.Instance.Setoids.BishopExp as Exp
open import Data.Real.Abstract.Exp.Bundles using (OrderedHeytingFieldWithNaturalExp; OrderedHeytingFieldWithLog)
import Semantics.Model.Reals

private
  module E = OrderedHeytingFieldWithNaturalExp Exp.orderedHeytingFieldWithNaturalExp
  module Lg = OrderedHeytingFieldWithLog Exp.orderedHeytingFieldWithLog

open Semantics.Model.Reals isOrderedHeytingField isPseudoOrderedLattice isArchimedean
  E.isNaturalExp Lg.isLog isSqrt isTrig _<?_ public
