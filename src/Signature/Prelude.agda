{-# OPTIONS --without-K --safe #-}

-- Primitive signatures, linalg operations, fusion laws, and theory.
module Signature.Prelude where

import Signature.Arith
import Signature.Cmp
import Signature.DecEq
import Signature.Defined
import Signature.Full
import Signature.Full.Theory
import Signature.Iota
import Signature.Linalg
import Signature.Linalg.Conv
import Signature.Linalg.DecEq
import Signature.Linalg.Einsum
import Signature.Linalg.Fuse
import Signature.Linalg.Laws
import Signature.Linalg.MapFuse
import Signature.Linalg.MapFuse.Base
import Signature.Linalg.Named
import Signature.Linalg.Pointwise
import Signature.Linalg.Theory
import Signature.Linalg.Theory.Sound
import Signature.Raw
import Signature.Real
