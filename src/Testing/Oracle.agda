{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The reference oracle for network tests (Testing.MLP, Testing.CNN):
-- the signature Σ = (Body ⊕ Cmp) ⊕ (Linalg ⊕ Iota) and its generators'
-- semantics over Semantics.Float.oracle, with every linalg result
-- tabulated once (memo).
--
-- Tensors denote functions, and the linalg reference computes an entry
-- by scattering over the whole iteration space; without sharing, each
-- layer recomputes the layers below it for every entry it reads, and
-- the cost multiplies through the network.  memo t returns the same
-- function, extensionally (lookup-tabulate and fromFin-toFin), so the
-- reference handler's results are unchanged; only their cost is.
------------------------------------------------------------------------

module Testing.Oracle where

open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (Vec; tabulate; lookup)

open import Syntax.Ty hiding (tabulate; lookup)
open import Syntax.Sig using (Sig; _⊕_)
open import Linear.Prod using (P; ⌜_⌝)
open import Linear.Shape using (size)
open import Linear.Shape.Flat using (toFin; fromFin)
open import Signature.Real using (Body)
import Signature.Real
open import Signature.Cmp as Cmp using (Cmp)
open import Signature.Linalg using (Linalg; map; reduce; mapReduce; scatterᵃ)
import Signature.Linalg
open import Data.Nat.Base using (suc; _+_)
open import Signature.Iota using (Iota; iota; uitofpᵀ; scalarᵀ; gather; scatterAdd; slice; pad; concat; reshape)
import Signature.Iota
open import Linear.Index using (ι; 𝟏; _⊗_)

open import Semantics.Float using (oracle; oracleOps; oracleCmp)
open import Semantics.Reference oracle using (RefCC; ⟦_⟧ᵀ; Car)

open import Signature.Full public using (Σ; eqΣ; printΣ)

open import Syntax.Free.Universal Σ RefCC ⟦_⟧ᵀ using (Gens)

module BodyR = Signature.Real.Reference oracle oracleOps
module CmpR  = Cmp.Reference oracle oracleCmp
module LinR  = Signature.Linalg.Reference oracle oracleOps
module IotaR = Signature.Iota.Reference oracle (Signature.Real.RealOps.bits oracleOps)

-- The same tensor, its entries computed at most once.
-- (The table is an argument of a named function, partially applied:
-- the compiled closure then holds one shared table.  A case_of_ or a
-- let is inlined and beta-reduced, which would rebuild it per entry.)
fromTable : ∀ {S s} → Vec (Car s) (size ⌜ S ⌝) → P S → Car s
fromTable {S} v p = lookup v (toFin ⌜ S ⌝ p)

memo : ∀ {S s} → (P S → Car s) → P S → Car s
memo {S} {s} t = fromTable {S} {s} (tabulate (λ i → t (fromFin ⌜ S ⌝ i)))

⟦_⟧ᴳ : Gens
⟦ inj₁ (inj₁ g) ⟧ᴳ = BodyR.⟦ g ⟧ᴳ
⟦ inj₁ (inj₂ g) ⟧ᴳ = CmpR.⟦ g ⟧ᴳ
⟦ inj₂ (inj₁ g@(map s {Z} _ _))               ⟧ᴳ x = memo {Z} {s} (LinR.⟦ g ⟧ᴳ x)
⟦ inj₂ (inj₁ g@(reduce s _ {T = T} _))        ⟧ᴳ x = memo {T} {s} (LinR.⟦ g ⟧ᴳ x)
⟦ inj₂ (inj₁ g@(mapReduce s _ {T = T} _ _ _)) ⟧ᴳ x = memo {T} {s} (LinR.⟦ g ⟧ᴳ x)
⟦ inj₂ (inj₁ g@(scatterᵃ s {T = T} _))        ⟧ᴳ x = memo {T} {s} (LinR.⟦ g ⟧ᴳ x)
⟦ inj₂ (inj₂ g@(iota s n))                     ⟧ᴳ x = memo {ι n} {s} (IotaR.⟦ g ⟧ᴳ x)
⟦ inj₂ (inj₂ g@(uitofpᵀ s t Z))                ⟧ᴳ x = memo {Z} {t} (IotaR.⟦ g ⟧ᴳ x)
⟦ inj₂ (inj₂ g@(scalarᵀ s))                    ⟧ᴳ x = IotaR.⟦ g ⟧ᴳ x
⟦ inj₂ (inj₂ g@(gather s t n Y Z))             ⟧ᴳ x = memo {Y ⊗ Z} {s} (IotaR.⟦ g ⟧ᴳ x)
⟦ inj₂ (inj₂ g@(scatterAdd s t n Y Z))         ⟧ᴳ x = memo {ι (suc n) ⊗ Z} {s} (IotaR.⟦ g ⟧ᴳ x)
⟦ inj₂ (inj₂ g@(slice s lo m hi Z))            ⟧ᴳ x = memo {ι m ⊗ Z} {s} (IotaR.⟦ g ⟧ᴳ x)
⟦ inj₂ (inj₂ g@(pad s lo m hi Z))              ⟧ᴳ x = memo {ι (lo + (m + hi)) ⊗ Z} {s} (IotaR.⟦ g ⟧ᴳ x)
⟦ inj₂ (inj₂ g@(concat s m n Z))               ⟧ᴳ x = memo {ι (m + n) ⊗ Z} {s} (IotaR.⟦ g ⟧ᴳ x)
⟦ inj₂ (inj₂ g@(reshape s S T))                ⟧ᴳ x = memo {T} {s} (IotaR.⟦ g ⟧ᴳ x)
