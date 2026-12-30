{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Effectful programs over the free cartesian category 𝓕 Σ.
--
-- `Prog H Γ B` is a program in a context Γ (an object: everything
-- bound so far) with H files open, returning a B.  Each step computes
-- its arguments from the context by a *pure* morphism of 𝓕 Σ and
-- extends the context with its result:
--
--   ret f            finish with f : Γ ⇒ B
--   call c a k       run command c on a : Γ ⇒ X, continue in Γ × Y
--   for n i b k      scf.for: n iterations of b from state i
--   if c t e k       scf.if
--   while i c b k    scf.while: test c, run b, while c holds
--   withFile p m b k open p, run b with it as file 0, close it
--
-- This is the free monad over the I/O commands, indexed by contexts
-- (Data.Container.Indexed.FreeMonad: a command's continuation is in
-- context Γ × Y; Syntax.Prog.FreeMonad proves that the fragment of
-- ret, call and share is exactly its free monad), extended with scoped operations (loops,
-- branches, file scopes) whose bodies are programs themselves.  With
-- `ret` as the embedding of pure morphisms, Prog forms a Freyd
-- category over 𝓕 Σ (`pre`: precomposition with pure morphisms,
-- `_>=>_`: Kleisli composition); Semantics.Prog proves the
-- interpretation functorial.
--
-- File handles are scoped (de Bruijn: file zero is the innermost open
-- file), so a file is always closed, and never used after closing.
------------------------------------------------------------------------

open import Syntax.Sig using (Sig)

module Syntax.Prog (Σ : Sig) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)
open import Data.String.Base using (String)

open import Syntax.Ty
open import Syntax.Free Σ hiding (Δ)
open import Semantics.IO public using (Mode; write; append; read)
open import Linear.Prod using (Prod; ι; _⊗_)

private
  variable
    H : ℕ
    Γ Δ X Y B C : Obj

-- Where object-level output goes.
data Out (H : ℕ) : Set where
  stdout stderr : Out H
  file          : Fin H → Out H

-- I/O commands, with typed arguments X and results Y.
--
-- Tensors are CSV in row-major order: one row per index of all but
-- the last dimension (a rank-0 tensor is one value on a line).
-- Reading takes the next size-of-S values of an open file, separated
-- by commas or whitespace.
data Cmd (H : ℕ) : Obj → Obj → Set where
  puts   : Out H → String → Cmd H 𝟙 𝟙                              -- a string
  print  : Out H → (s : Scalar) → Cmd H (‵ scalar s) 𝟙               -- a scalar, in decimal
  printT    : Out H → (S : Prod) (s : Scalar) → Cmd H (‵ tensor S s) 𝟙  -- a tensor, as CSV
  readT     : Fin H → (S : Prod) (s : Scalar) → Cmd H 𝟙 (‵ tensor S s)  -- a tensor, from a file (CSV)
  writeBinT : Fin H → (S : Prod) (s : Scalar) → Cmd H (‵ tensor S s) 𝟙  -- a tensor, raw binary
  readBinT  : Fin H → (S : Prod) (s : Scalar) → Cmd H 𝟙 (‵ tensor S s)  -- a tensor, from raw binary

Index Bit : Obj
Index = ‵ scalar index
Bit   = ‵ scalar i1

data Prog : ℕ → Obj → Obj → Set where
  ret      : Γ ⇒ B → Prog H Γ B
  call     : Cmd H X Y → Γ ⇒ X → Prog H (Γ × Y) B → Prog H Γ B
  for      : (n : ℕ) → Γ ⇒ X → Prog H ((Γ × Index) × X) X → Prog H (Γ × X) B → Prog H Γ B
  if       : Γ ⇒ Bit → Prog H Γ Y → Prog H Γ Y → Prog H (Γ × Y) B → Prog H Γ B
  while    : Γ ⇒ X → (Γ × X) ⇒ Bit → Prog H (Γ × X) X → Prog H (Γ × X) B → Prog H Γ B
  withFile : String → Mode → Prog (suc H) Γ Y → Prog H (Γ × Y) B → Prog H Γ B
  -- A pure value computed once and bound: k sees it as the context's
  -- last entry.  (ret f >>=ᴾ k substitutes f into k instead, so every
  -- use recomputes it; share-sem: the meaning is the same.)
  share    : Γ ⇒ X → Prog H (Γ × X) B → Prog H Γ B
  -- Embarrassingly parallel pure loop: evaluates b independently at
  -- index 0 .. n-1 and stacks the results into a tensor of shape n × S.
  -- Emits scf.forall (sequential under --scf-forall-to-for, multi-core
  -- under OpenMP, or GPU blocks under the GPU pipeline).
  parFor   : (n : ℕ) (S : Prod) (s : Scalar) → (Γ × Index) ⇒ ‵ tensor S s →
             Prog H (Γ × ‵ tensor (ι n ⊗ S) s) B → Prog H Γ B

------------------------------------------------------------------------
-- Freyd structure

-- Precomposition with a pure morphism (reindexing the context).
pre : Γ ⇒ Δ → Prog H Δ B → Prog H Γ B
pre f (ret g)            = ret (g ∘ f)
pre f (call c a k)       = call c (a ∘ f) (pre (f ⁂ id) k)
pre f (for n i b k)      = for n (i ∘ f) (pre ((f ⁂ id) ⁂ id) b) (pre (f ⁂ id) k)
pre f (if c t e k)       = if (c ∘ f) (pre f t) (pre f e) (pre (f ⁂ id) k)
pre f (while i c b k)    = while (i ∘ f) (c ∘ (f ⁂ id)) (pre (f ⁂ id) b) (pre (f ⁂ id) k)
pre f (withFile p m b k) = withFile p m (pre f b) (pre (f ⁂ id) k)
pre f (share g k)        = share (g ∘ f) (pre (f ⁂ id) k)
pre f (parFor n S s b k) = parFor n S s (b ∘ (f ⁂ id)) (pre (f ⁂ id) k)

-- Kleisli composition: run p, then q on its result.
infixr 1 _>=>_
_>=>_ : Prog H Γ B → Prog H B C → Prog H Γ C
ret f            >=> q = pre f q
call c a k       >=> q = call c a (k >=> q)
for n i b k      >=> q = for n i b (k >=> q)
if c t e k       >=> q = if c t e (k >=> q)
while i c b k    >=> q = while i c b (k >=> q)
withFile p m b k >=> q = withFile p m b (k >=> q)
share g k        >=> q = share g (k >=> q)
parFor n S s b k >=> q = parFor n S s b (k >=> q)

-- Strength: keep (a view g of) the context alongside the result.
keep : Δ ⇒ Γ → Prog H Δ B → Prog H Δ (Γ × B)
keep g (ret f)            = ret ⟨ g , f ⟩
keep g (call c a k)       = call c a (keep (g ∘ π₁) k)
keep g (for n i b k)      = for n i b (keep (g ∘ π₁) k)
keep g (if c t e k)       = if c t e (keep (g ∘ π₁) k)
keep g (while i c b k)    = while i c b (keep (g ∘ π₁) k)
keep g (withFile p m b k) = withFile p m b (keep (g ∘ π₁) k)
keep g (share h k)        = share h (keep (g ∘ π₁) k)
keep g (parFor n S s b k) = parFor n S s b (keep (g ∘ π₁) k)

-- Monadic bind: run p, then k with the context and p's result.
infixr 1 _>>=ᴾ_
_>>=ᴾ_ : Prog H Γ Y → Prog H (Γ × Y) B → Prog H Γ B
p >>=ᴾ k = keep id p >=> k

-- Sequencing, discarding a unit result.
infixr 1 _⨾_
_⨾_ : Prog H Γ 𝟙 → Prog H Γ B → Prog H Γ B
p ⨾ q = p >>=ᴾ pre π₁ q

------------------------------------------------------------------------
-- Commands as programs

putsᴾ : Out H → String → Prog H Γ 𝟙
putsᴾ o s = call (puts o s) ! (ret π₂)

printᴾ : Out H → (s : Scalar) → Γ ⇒ ‵ scalar s → Prog H Γ 𝟙
printᴾ o s f = call (print o s) f (ret π₂)

printTᴾ : Out H → ∀ S s → Γ ⇒ ‵ tensor S s → Prog H Γ 𝟙
printTᴾ o S s f = call (printT o S s) f (ret π₂)

readTᴾ : Fin H → ∀ S s → Prog H Γ (‵ tensor S s)
readTᴾ j S s = call (readT j S s) ! (ret π₂)

writeBinTᴾ : Fin H → ∀ S s → Γ ⇒ ‵ tensor S s → Prog H Γ 𝟙
writeBinTᴾ j S s f = call (writeBinT j S s) f (ret π₂)

readBinTᴾ : Fin H → ∀ S s → Prog H Γ (‵ tensor S s)
readBinTᴾ j S s = call (readBinT j S s) ! (ret π₂)

parForᴾ : (n : ℕ) (S : Prod) (s : Scalar) → (Γ × Index) ⇒ ‵ tensor S s → Prog H Γ (‵ tensor (ι n ⊗ S) s)
parForᴾ n S s b = parFor n S s b (ret π₂)

skip : Prog H Γ 𝟙
skip = ret !
