# Design roadmap: using categorical semantics and logic more fully

An audit of where the library under-uses its categorical foundation,
and what to do about it. The aim of the library is high-level,
powerful abstractions that compile to fast code, so the test for each
item is: does it give the user leverage?

Method and confidence: written from module headers and a few
definitions (`Syntax.Free`, `Syntax.Term`, `Syntax.Prog`,
`Signature.Linalg*`, `Codegen.*`, `AD.*`, `Linear.Lin`), not from the
proofs. Each point below is a hypothesis to confirm before acting on
it. Any change to `Syntax.Free` touches every interpretation, so each
needs a plan against the limits in docs/STYLE.md (4 GB, 60 s per
module). See also [Factorization.md](Factorization.md) for what could
be split out.

## What is already used well

- **Interpretation by universal property.** The reference semantics,
  `emit` and AD all come from `Syntax.Free.Universal`.
- **Code as a category.** `Codegen.Category` quotients SSA blocks by
  "same dataflow", so α-equivalence, dead code, op order and sharing
  are equalities, and CSE needs no separate bookkeeping.
- **Effects.** `Syntax.Prog` is a free monad over the I/O commands with
  Freyd structure over the pure category, and its semantics is proven
  functorial (`Semantics.Prog`).
- **Linear algebra.** `Linear.Lin` is a category with biproducts.

## Gaps, in priority order

### 1. The theory of a signature is not first-class

- `_≈_` in `Syntax.Free` has only the cartesian laws.
- Fusion (`Signature.Linalg.Fuse`), map-into-map fusion (`MapFuse`) and
  CSE are each proven as "equal in every model" for one hand-written
  pass.
- Consequence: a user cannot state a rewrite of their own as an
  equation; the pipeline cannot compose or reuse rewrites.
- Direction: let a signature carry equations, so the free category is
  quotiented by a theory. The existing fusion laws
  (`Signature.Linalg.Laws`) become axioms. A rewrite is then an
  oriented axiom, proved sound once. A user op gets fusion by
  declaring its laws, not by writing a pass.
- Risk: the quotient makes the free category's `_≈_` larger, and
  every functor out of it must respect the axioms. That is an
  obligation per interpretation (reference semantics: free; codegen
  and AD: real work).

### 2. No exponentials or coproducts in the pure category

- `Obj` is `𝟙`, base types and `×`. There are no function values, no
  sums, and no `Bool` as `1 + 1`.
- `Surface` uses Agda's own λ for binders, and a variable must not be
  used inside a nested `fun`. So a user-written higher-order combinator
  (a `mapT f` taking a morphism) does not stay first-class.
- Conditionals and loops exist only in `Prog` (`scf.if`, `scf.for`,
  `scf.while`), on the effectful side.
- Direction:
  - Add coproducts (and distributivity) so branching in pure code is
    a morphism.
  - Give iteration a categorical treatment (iteration or trace
    structure) instead of treating it as an effect.
  - Add exponentials only if the compiler can defunctionalise them
    away before emission; otherwise they cost performance.
- Possibly deliberate: a first-order language is what compiles cleanly
  to MLIR. Decide that explicitly and record it in PLAN.md.

### 3. AD stops at the pure free category, and is not a functor

- `AD.Reverse` covers `∘`, `⟨,⟩`, projections and generators, and does
  not cover `Prog`, so it cannot differentiate through `for` or `if`.
  Training loops are written by hand.
- `R f` is a syntax transformation, with transposition proved against
  a separately defined forward derivative `T`. It is not presented as
  a functor into a derivative category, which would give composition,
  products and reuse from the universal property.
- `Linear.Lin` is a category, but AD does not visibly target it as the
  codomain of the linear part of a derivative.
- Direction: forward and reverse derivatives as functors into a
  (reverse) derivative category; reverse is then the dual of forward
  by construction. Together with items 2's iteration, differentiate
  loops. This overlaps with the AD library extraction
  ([Factorization.md](Factorization.md) §3).

### 4. Monoidal structure is implicit

- Tensor shapes (`⊗`, `⊕`), einsum and index maps behave like
  (symmetric) monoidal structure, but are encoded by hand
  (`Linear.Shape`, `Linear.Index`, `Linear.Prod`).
- The compiler does not know that `map` is natural, or how `reduce`
  and `map` interact.
- Direction: state shapes as a monoidal category with `map` as a
  strong functor, so fusion, scatter/gather duality and einsum
  rewrites follow from naturality and coherence instead of
  per-pattern proofs.

### 5. Rewrites are a fixed pipeline, not a rewrite system

- `fuse`, `mfuse` and CSE are separate proven passes, matched through
  views and tied to `Linalg`.
- Direction: after (1), a rewrite engine over a theory, with soundness
  checked once, so a new signature gets optimisation by supplying
  axioms.

### 6. Pointwise equality in tensor proofs

- `Signature.Linalg.Pointwise` and `≋` stop at extensionality of a
  hand-built tensor type, not at equality in a category of shapes.
  Compositional laws are harder to state than they need to be.
- Direction: follows from (4).

## Suggested order

1. Equational theories on signatures (1). Items 5 and 6 build on it.
2. Coproducts and iteration in the pure category (2), then AD through
   them (3).
3. AD as functors into a derivative category (3), alongside the AD
   library extraction.
4. Monoidal treatment of shapes and `map` (4).

## Open questions

- Is a first-order pure language a goal or an accident? (2)
- How much of `Linear.*` can be stated once as a monoidal category
  without exceeding the 60 s module limit? (4)
- Which of the existing per-pass proofs are already instances of the
  equational theory in (1), and so could be deleted? (Check
  `Signature.Linalg.Laws` first.)
