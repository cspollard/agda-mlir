# Style and engineering guidelines

These rules apply to every change, by people or by agents. They are
binding: a change that breaks one is not finished. PLAN.md §1.7 is
the original statement of the engineering constraints; this file
expands it.

## Design

- **Categorical semantics comes first.** Programs are morphisms of a
  free category over a signature. Every interpretation (semantics,
  codegen, AD, rewrites) is a functor obtained from the universal
  property. Functoriality and naturality are proven, not incidental.
  When there is a choice, prefer a design in which a property follows
  from a universal property or a container morphism.
- **New primitives are generators.** A primitive goes into a signature
  (`src/Signature/`) with every piece it needs:
  - its reference semantics, and its value in the float oracle
    (`Semantics.Float`);
  - its MLIR printer, and decidable equality (`Signature.DecEq`), which
    answers `Same`: match the types' equalities, never the generators'
    (nor a proof about a literal) outside a proof;
  - its derivative: the semantic tangent `Tᴳ` and domain `Defᴳ`
    (`AD.Body.Semantics` / `AD.Full.Semantics`); its linear part `Dᴸ`
    (`AD.Body.Lin.Tangent`, `AD.Linalg.Lin.Tangent` or `AD.Full.Lin`),
    with a new linear generator and its transpose if no existing one
    fits; and the matching cases of the proofs about them (`Link` or
    `Correct`: `T` is the linear part; `Adjoint`; `Eval`/`EvalSem`;
    `Domain`).  The type checker lists the missing cases; ADPlan.md §3a
    maps the modules.  A linear generator with no primal counterpart
    makes `ev`, and so `grad`, report "no derivative" (`nothing`);
  - its case in the derivative theorems: for a scalar primitive, a
    lemma from agda-reals' `IsDerivative` rules in
    `AD.Body.Deriv.Prim`; for a tensor generator, its case in
    `AD.Full.Deriv`, which should follow by composing the generic
    lemmas of `Linear.Deriv` (pullback, sums over fibres, pointwise).
    Needing bespoke analysis there is a sign of a missing abstraction;
  - tests.

  Raw MLIR (`Signature.Raw`) is an escape hatch, not a design.

  Before adding a generator, ask whether the function is definable from
  existing ones. If it is, write it as a derived combinator in
  `Surface.Derived` (see `tanh`): differentiation, proofs and emission
  come for free, and none of the items above apply. Choose a formula that
  is stable at the extremes (exp overflow gives `inf/inf`).
- **Scalars are abstract.** Proofs use abstract semirings, or ordered
  Heyting fields from agda-reals when division, order or exp/log are
  needed. Never use Agda floats for reals: Float is a lawless test
  oracle only. Emitted code is correct up to floating-point effects.
- **Laws are hypotheses, never postulates.** A law about a primitive
  is a field of a record such as `Semantics.Lawful.LawfulReal`,
  preferably one of agda-reals' abstract structures (`IsLog`,
  `IsNaturalExp`, `IsSqrt`, `IsTrig`, …). Add a law only when a proof
  uses it, and keep records layered so each theorem asks only for what
  it needs: `LawfulReal` for the transpose theorems, `LawfulDeriv`
  (lattice, Archimedean, `IsTrig`, …) and `LawfulTies` (max at ties)
  only for the derivative ones.
- **Lawless operations are parameters.** Operations with no useful
  laws (integer bit operations, random-number hashes) are fields of
  an op record (`BitOps` in `RealOps`) that the semantics takes as
  parameters. The oracle instantiates them concretely. No theorem
  depends on their behaviour. Random numbers need no laws.
- **Partiality is a hypothesis.** Division, `ln`, `sqrt` and similar
  operations are total in the syntax. Their domains enter theorems as
  `Def` hypotheses, never as assumptions. Derivative theorems need
  their domain conditions uniformly on an interval (a bound away from
  0; for max a strict winner, `NoTie`; for max reductions entries that
  stay below the maximum or equal to it, `UniformMax`), because constructively a pointwise
  condition on a compact interval does not give a uniform bound; prove
  that the uniform condition implies `Def` pointwise.

## Agda rules

- `{-# OPTIONS --without-K --safe #-}` on every module except
  `Driver.Main`, which does IO. (Not `--cubical-compatible`:
  agda-categories is `--without-K`.)
- **No `with` clauses and no `rewrite`.** Use helper functions,
  `let` on records, and explicit `trans`/`cong`/`subst` proofs.
- **No instance arguments**: no `instance` blocks and no `⦃ … ⦄`,
  including the stdlib's (`NonZero` for `_/_` and `_%_`: use
  `Linear.NatDiv`). Pass evidence explicitly, or compute it with a
  decidable `True (…)` as an irrelevant implicit (`.{True (isFloat s)}`),
  which is solved by computation on closed programs. Code that is
  generic in the scalar type must pass such evidence explicitly.
- **No postulates, and no holes in committed code.**
- **Ring solving:** the reflective `RingSolver` fails on abstract rings.
  Use agda-reals' non-reflective `Data.Real.Abstract.Solver.Ring`, or
  the stdlib's `NaturalCoefficients` solver.
- **Names and fixity:** declare fixity for every new operator
  (`infixl 6 _−_`, `infixl 7 _÷_`). Rename imports that clash (for
  example, `refl` of a setoid as `≈refl`) instead of qualifying
  everywhere.
- **Large proof terms:** for domain proofs (`Def`), explicit `lift tt`
  trees are fine. Proofs that follow a program's structure should
  recurse on it rather than unfold it.

## Resource limits

- Type-checking must fit in **4 GB of heap**. The Makefile passes
  `+RTS -M4G`. The generator executable is capped too (baked in with
  `-with-rtsopts=-M4G`).  The make targets check one module per Agda
  process (`scripts/check-each.py`), because one process keeps the
  memory of every module it has checked; do the same rather than
  checking an aggregate from cold.
- **Every module must type-check in under 60 s.** Check with
  `make profile`, which builds from scratch.  Each time it prints
  includes loading the module's dependencies.  Today the whole project
  takes about 25 min that way (2026-12-23, 288 processes) and the
  slowest modules are `NN.CNN.Deriv` (about 50 s) and
  `UAT.Link.Transformer` (about 25 s).
  Split a module that approaches the limit.
- **Measure small first.** Before running anything large (a long test
  run, a big generated program, a benchmark), measure time and peak
  memory on a small input with `/usr/bin/time -l`. Run large jobs one
  at a time, not in parallel. The machine is shared.
- **Sharing in code that runs** (the generator and the oracle): Agda's
  `let` is substitution, and the stdlib's `case_of_` is inlined, so
  neither shares a value at run time. To share, pass the value as an
  argument to a named function and partially apply it (see
  `Testing.Oracle.memo`). Pattern lambdas also share. Avoid unary or
  unbounded arithmetic in the oracle.
- **Disk:** scratch output goes in `build/scratch/`, which is not
  tracked. `make clean` removes `build/` and `_build/`.

## Libraries and environment

- Libraries are stdlib 2.3, agda-categories, agda-reals and agda-nn, the
  last two as the pinned submodules `lib/agda-reals` and `lib/agda-nn`.
  They are found through the generated `build/libraries`. **Never edit
  `~/.agda/libraries`**, and never change the contents of
  `lib/agda-reals`. Move a pin deliberately in a commit of its own, and
  say what it brings; run `make pins` and `make check` after it.
- **Changing agda-nn.** It is a repository of its own, with its own
  rules and checklist. Change it on a branch, in `lib/agda-nn` or another
  clone, and push the commit before pinning it here, or CI cannot fetch
  it.
- **One agda-reals.** agda-nn pins agda-reals too, and both pins must
  agree (`make pins`). Move agda-reals in agda-nn first, then both pins
  here in one commit. Do not initialise submodules recursively.
- **Lemmas for agda-reals.** A lemma that is only about agda-reals'
  structures (ordered Heyting fields, pseudo-orders and lattices,
  `∣_∣`, `Σ[<]`) goes in agda-nn's `Upstream.*`, with a row in its
  [UPSTREAM.md](https://github.com/cspollard/agda-nn/blob/main/UPSTREAM.md), also when only this repository needs it;
  not in the module that first needs it. Before writing one, search
  agda-reals for it (including under another name).
- **LLVM/MLIR is pinned** to 23.x. MLIR syntax and transform-dialect
  behaviour change between releases; re-test everything after any bump.
- **No downloads without explicit permission.** The one download,
  `make mnist`'s fetch of MNIST, has already been made.

## Documentation

- **Floating-point deviations** go in PLAN.md §1.8. Any change that
  introduces a new way for emitted code to differ from the
  abstract-scalar semantics must add an entry there, in the same
  change. Examples: a new fused or reordered reduction, a `math.*`
  approximation, an undefined case, a fast-math flag.
- **PLAN.md** records the work as it happens: what was done, how it
  was measured, what is fragile, and what comes next. Update §5
  (status) when a milestone moves.
- New make targets go in README.md. Performance practice goes in
  docs/PERFORMANCE.md.
- Comments in Agda explain *why*. A module's header comment states
  what it proves or provides.

## Tests

- Every new primitive or emitted construct gets an oracle comparison
  in the relevant `make test-*` target. Comparisons are bit-exact where
  the operations are exact (integers, random numbers); otherwise they
  use a stated tolerance, because the oracle computes f32 in double.
- **A test must be able to fail.** When a test guards against a
  specific problem, check that it fails without the fix: break the
  output on purpose, or run the old code.

## Before committing

Enable the hook once per clone; it runs `make docs-check` on every
commit:

```
git config core.hooksPath .githooks
```

All of these must pass, and the results go in the commit message or
in PLAN.md:

```
make check
make docs-check              # links, module names, make targets, pins
make test-harness            # the test comparisons and docs-check can fail
make profile                 # every module < 60 s
make test-linalg
make test-grad
make test-forward
make test-io
make test-random N=50 SEED=31
make test-rng
make mnist                   # MLP 96.84%, CNN 96.88%, 100% agreement with NumPy
make mnist-train             # 97.51%, init and replay checks pass
make mnist-train-adam        # 97.49% (AdamW), init and replay checks pass
make mnist-train-cnn         # 97.62%, init and replay checks pass
```

Then grep the changed Agda files for `with`, `rewrite`, `instance`,
`postulate` and holes (`{!`, `?`).

The MNIST accuracies are the current reference values. A change that
moves them must say why, for example new initial weights, a new batch
order or a new float deviation. (Training starts from in-DSL He
initialisation with seed 0 and shuffles the training set every epoch
with shuffle seed 0; other initialisation seeds move the CNN's
accuracy between about 97.4% and 97.95%, measured before 2026-12-22.)  The CNN's
value moved from 97.43% to 97.62% on 2026-12-22, when tied maxima began
to share the gradient (PLAN.md §1.8): a different gradient at ties,
which the NumPy replay follows.
