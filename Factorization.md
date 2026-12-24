# Factorization: what could leave this repository

Which parts of agda-MLIR could become self-contained libraries, or go
upstream to agda-reals. This is an assessment from module headers,
import lists and PLAN.md, not a worked-out extraction. Before moving
anything, trace the import graph of the modules involved.

## 1. Standalone libraries

### 1a. Free cartesian category over a signature (best candidate)

- Modules: `Syntax.Sig`, `Syntax.Ty`, `Syntax.Free`,
  `Syntax.Free.{Category,Objects,Subst,Universal,DecEq}`, `Syntax.Term`,
  `Syntax.Term.Sound`.
- Generic in the signature (`Sig = Obj → Obj → Set`, open under `_⊕_`),
  but **not yet in the base types**: `Syntax.Ty` fixes `Ty` to MLIR
  scalars (`i1 i32 i64 index f32 f64`) and tensors with shapes from
  `Linear.Prod`. Extraction therefore starts by parameterising `Ty`
  (or `Obj`) over a set of base types and moving the MLIR scalars and
  tensor types into this project. Everything downstream already
  treats base types as `‵ t`, so this should be a mechanical change,
  but it touches every module that pattern-matches on `Ty`.
- Otherwise depends only on stdlib and agda-categories.
- `Syntax.Free.Universal` gives a strictly cartesian functor into any
  `CartesianCategory`, plus uniqueness. Every interpretation here
  (reference semantics, codegen, AD, rewrites) is built from it.
- agda-categories has no free cartesian category over a signature with
  a proven universal property.
- To decide: whether `Syntax.Prog` (effectful programs, Freyd
  structure) comes along. Check that nothing in these modules mentions
  tensors or floats.

### 1b. Reverse and forward AD over any signature (see §3)

### 1c. Shapes, finite sums and matrices over a semiring

- Modules: `Linear.Shape`, `Linear.Sum`, `Linear.Prod`, `Linear.Lin`
  (the category of matrices), `Linear.Index`, `Linear.Index.Affine`,
  `Linear.Reindex`.
- The most coupled tier: `Linear.Einsum` and the affine window maps are
  tied to `Signature.Linalg`. Extract only the shape, sum and `Lin`
  core and leave the einsum machinery here.

### 1d. Universal approximation theorems (done 2026-12-24: agda-nn)

- Modules: `UAT.*` except `UAT.Link.*` ([UAT.md](https://github.com/cspollard/agda-nn/blob/main/UAT.md)). Built for
  extraction from the start: they import only the standard library and
  agda-reals. `UAT.Link.*` (which relates the network models to `NN`)
  stays here.
- They are now the library
  [agda-nn](https://github.com/cspollard/agda-nn), used here as the pinned
  submodule `lib/agda-nn`. The staging folder `Upstream.*` and its ledger
  went with them, so nothing had to land in agda-reals first. Later,
  parts (`UAT.PL`, `UAT.Poly`, box continuity) may go on to agda-reals,
  after asking. The steps, and the chain of libraries it belongs to, are
  in `OtherLibrariesPlan.md` of the qbs repository ("Splitting off
  agda-nn").

## 2. Contributions to agda-reals

Tracked in [UPSTREAM.md](https://github.com/cspollard/agda-nn/blob/main/UPSTREAM.md), agda-nn's ledger, which its
`make upstream` checks against the staging modules `Upstream.*`. In summary:

- **Staged lemmas** (agda-nn's `Upstream.*`, mirroring their targets): order,
  lattice, `∣_∣` and field lemmas, among them the two of the former
  `Algebra.Ordered.Lemmas` that agda-reals still lacks (`0<+0≤`,
  `*-cancelʳ`; its other three were already in agda-reals under other
  names and were dropped). The easiest contribution: a batch per
  target module.
- **Lattice hypotheses behind `LawfulDeriv` / `LawfulTies`**
  (pseudo-ordered `_∨_`/`_∧_`; agda-reals states `∣x∣` with different
  hypotheses). Probably an issue or a small PR. Talk to the maintainer
  first.
- **Derivative rules** in `AD.Body.Deriv.Prim`: add, mul, quotient,
  sqrt, sin, cos, and max away from ties, as `IsDerivative` facts.
  Separate the general calculus from the AD-specific path conditions
  (`Apart`, `Pos`, `NoTie`) before offering them. Ask first.

## 3. A separate AD library

Yes, and it is already mostly separated. No `AD.*` module needs the MLIR
emitter for its proofs (`AD.Full.EndToEnd`, which states the result for
the emitted block, is the exception and stays here). AD is a functor out
of the free cartesian category, with reverse mode the transpose of the
forward one, and its proofs are over a set-valued semantics.

### Layers, by what they depend on (2026-12-22)

| Layer | Modules | Depends on |
|---|---|---|
| Specification | `AD.Model`, `AD.Model.Deriv` | `Syntax.{Free,Sig,Ty}`, `Syntax.Free.Universal` |
| Linear fibre (CHAD) | `Syntax.Lin.*`, `AD.Tan`, `AD.Lin.{Tangent,Forward,Reverse}` | the above syntax and agda-categories; generic in the signature. `AD.Tan` also imports `Signature.Arith` |
| Bundle forward mode | `AD.Forward` | `Syntax.{Sig,Ty}`, `Syntax.Free.{Category,Universal}` |
| Scalar primitives | `AD.Body.*` | `Signature.{Arith,Real}`, `Semantics.{Reference,Lawful}`, agda-reals |
| Tensor primitives | `AD.Linalg.*`, `AD.Full.*`, `AD.Forward.{Body,Linalg}` | the above, `Signature.{Cmp,Iota,Linalg,Full}`, `Linear.*` |

The first three rows are the part to extract: forward and reverse
derivative categories over a free cartesian category, usable with any
signature.

### Work needed before it can move

1. **Parameterise base types.** The generic layer mentions `Ty` and
   `‵ t`, and `AD.Tan` asks `Signature.Arith` which types are floats. It
   needs the generic `Ty` of §1a, with "has a tangent" as a parameter.
   This is the main blocker, shared with the free-category extraction.
2. **Choose one forward mode.** `AD.Forward` (bundles, emitted by the
   forward tests) and `AD.Lin.Forward` (the linear one `grad` uses) both
   exist. Decide whether the library carries both.
3. **Split proof obligations by what they need.** Transposition needs a
   semiring and inner products (stdlib, agda-categories); derivatives
   need `IsDerivative` (agda-reals). Keep the smaller dependency small.
4. **Split `Semantics.Lawful`.** `LawfulDeriv` and `LawfulTies` belong
   with the AD library's scalar examples; `LawfulReal` mentions float
   scalars and stays here.
5. **Keep the deviations here.** The IEEE issues (§1.8: skipped `0 · y`,
   `−0 + 0`) concern emission.

### What stays with agda-MLIR

The tensor and full-signature instances, which use `Linear.*`, and
`AD.Select`. The scalar layer (`AD.Body.*`) could later move to an
examples package, if the scalar signature is made independent of MLIR
types.

### What it buys

- AD can be checked without the MLIR pipeline, and reused by other
  backends and signatures.
- The smaller library stays further inside the 4 GB and 60 s limits.
- As far as I know the ecosystem lacks reverse derivative categories
  over a free cartesian category.

## 4. Not good candidates

- Codegen, the MLIR emitter and CSE, `Driver`, `runtime`: specific to
  this project and to the MLIR syntax of the pinned LLVM release.
- `Signature.*`, `NN.*`, `Testing.*`: the application layer.
- `Semantics.Float`: models floats, the opposite of agda-reals'
  purpose.
- `NN.Random`: the RNG is deliberately lawless; the long-term plan is a
  QBS library, so it is not ready to publish.

## 5. Suggested order

1. Offer the staged lemmas of agda-nn's UPSTREAM.md to agda-reals, after
   asking. (agda-nn itself, §1d, is done.)
2. Parameterise `Syntax.Ty` over base types inside this repository
   (§1a); everything else is unaffected if it is done right.
3. Extract the free cartesian category (§1a).
4. In this repository, separate the generic AD layer (`AD.Model*`,
   `Syntax.Lin*`, `AD.Lin.*`, `AD.Tan`) (§3). Then extract it on top of
   the free category.
5. Offer the derivative rules (§2) to agda-reals, after asking.
6. Consider the `Linear` core (§1c) last.

Steps 3 and 4 produce the two libraries this project would then consume,
as it consumes agda-reals and agda-nn now.
