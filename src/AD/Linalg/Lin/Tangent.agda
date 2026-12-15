{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The linear derivative `Dᴸ σ` of each Linalg generator (ADPlan.md,
-- Stage 2): a linear term over the generator's input.
--
--   map                    lmap
--   reduce sum, scatterᵃ   lreduce, lscatter (linear)
--   reduce max             lreduce ∘ lmask   (mask by the max y)
--   mapReduce sum          lreduce ∘ lmap
--   mapReduce max          lreduce ∘ lmask ∘ lmap  (mask by the body's
--                          value, the tensor `map s fs b`, and the max)
--
-- The same decomposition as AD.Forward.Linalg.Syntax, whose emitted
-- program fuses it.
------------------------------------------------------------------------

module AD.Linalg.Lin.Tangent where

open import Syntax.Ty
open import AD.Tan using (TanO)
open import Signature.Linalg
open import AD.Linalg.Lin
open import Syntax.Free Linalg as F hiding (Δ)
open import Syntax.Lin.Core Linalg ΛLSig

Dᴸ : ∀ {A B} → Linalg A B → Lin A (TanO A) (TanO B)
Dᴸ (map s fs b)                       = lgen (lmap s fs b) id
Dᴸ (reduce s sumᶜ g)                  = lgen (lreduce s g) !
Dᴸ (reduce s maxᶜ g {w})              =
  lgen (lreduce s g) ! ∘ˡ lgen (lmask s g) ⟨ id , gen (reduce s maxᶜ g {w}) ⟩
Dᴸ (mapReduce s sumᶜ fs g b)          = lgen (lreduce s g) ! ∘ˡ lgen (lmap s fs b) id
Dᴸ (mapReduce s maxᶜ fs g b {w})      =
  lgen (lreduce s g) !
  ∘ˡ (lgen (lmask s g) ⟨ gen (map s fs b) , gen (mapReduce s maxᶜ fs g b {w}) ⟩
      ∘ˡ lgen (lmap s fs b) id)
Dᴸ (scatterᵃ s g)                     = lgen (lscatter s g) !

import AD.Lin.Tangent {Linalg} ΛL as T
open T.Extend Dᴸ public using (tan)
