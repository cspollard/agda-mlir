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

### 1d. Universal approximation theorems (planned for extraction)

- Modules: `UAT.*` except `UAT.Link.*` ([UAT.md](UAT.md)). Built for
  extraction from the start: they import only the standard library and
  agda-reals, and `UAT.Link.*` (which relates the network models to
  `NN`) stays here.
- When: once the one-dimensional ReLU theorem and its link to `NN.MLP`
  stand (UAT.md phases 1–2). Where: its own library by default, or
  parts (`UAT.PL`, `UAT.Poly`, box continuity) upstream to agda-reals,
  after asking (UAT.md §6).

## 2. Contributions to agda-reals

Tracked in [UPSTREAM.md](UPSTREAM.md), the ledger, which `make upstream`
checks against the staging modules `src/Upstream/`. In summary:

- **Staged lemmas** (`src/Upstream/`, mirroring their targets): order,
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

Yes, and it is already mostly separated. No `AD.*` module imports
`Codegen.*`; the only mentions of codegen are in comments, and
`Semantics.Float` (the oracle) is not imported either. Reverse-mode AD
here is a syntax transformation on the free cartesian category, and
its correctness proofs are stated over a set-valued semantics, not
over MLIR.

### Layers, by what they depend on

*Note (2026-12-19).*  The hand-written reverse mode (`AD.Reverse`,
`AD.Reverse.Correct`, `AD.Body`, `AD.Body.Correct`, `AD.Full`,
`AD.Full.Correct`) has been deleted; `grad` is the transposed forward
mode of the linear fibre layer (ADPlan.md 3b.5).  The generic layer is now
`AD.Model` (specification) and `AD.Model.Deriv` (formerly
`AD.Reverse.Deriv`); the per-signature specifications are
`AD.Body.Semantics` and `AD.Full.Semantics`.  The text below predates
this and is kept as written.

| Layer | Modules | Depends on |
|---|---|---|
| Generic | `AD.Reverse`, `AD.Reverse.Correct`, `AD.Reverse.Deriv` | `Syntax.{Free,Sig,Ty}`, `Syntax.Free.Universal` only (plus stdlib, agda-categories) |
| Linear fibre (CHAD, ADPlan.md) | `Syntax.Lin*`, `AD.Tan`, `AD.Lin.Tangent`, `AD.Lin.Forward` | `Syntax.{Free,Sig,Ty}`, `Syntax.Free.Universal`, agda-categories; generic in the signature (added 2026-12-15; the Body and Linalg instances `AD.Body.Lin*`, `AD.Linalg.Lin*` belong with the scalar and tensor layers) |
| Scalar primitives | `AD.Body`, `AD.Body.Correct`, `AD.Body.Deriv`, `AD.Body.Deriv.Prim` | `Signature.{Arith,Real}`, `Semantics.{Reference,Lawful}`, agda-reals |
| Tensor primitives | `AD.Full`, `AD.Full.Correct`, `AD.Full.Deriv`, `AD.Full.Deriv.Max` | the above, plus `Signature.{Cmp,Iota,Linalg,Full}`, `Linear.*` |

### What the generic layer is

- `AD.Reverse` is parameterised by a signature `Σ`, a `zeroᵗ` and a
  `plusᵗ` for each base type `t` (both optional, `Maybe`), and each
  generator's reverse derivative (also optional). A generator with no
  rule makes every morphism using it have no reverse derivative.
  `R f : A × B ⇒ A` is defined by structural recursion (reverse
  derivative categories, Cockett et al., CSL 2020). `Rᵒ` is the same
  with symbolic zero cotangents.
- `AD.Reverse.Correct` proves, over a set-valued semantics, a semiring
  `K` and an inner product on each base type, that
  `Def f x → ⟨ R f (x , b) , v ⟩ ≈ ⟨ b , T f x v ⟩`, and the same for
  `Rᵒ`. Each generator contributes the same statement for its own
  rule. This is the transpose theorem.
- `AD.Reverse.Deriv` proves that `T` is a derivative along paths, for
  any relation `D` that says "`q′` is the derivative of `q`" on each
  base type. Composition, pairing and projections hold by definition
  (the chain rule is functoriality), so only generators need work.
- This is the part to extract: reverse (and forward) derivative
  categories over a free cartesian category, usable with any
  signature.

### Work needed before it can move

1. **Parameterise base types.** `AD.Reverse` mentions `Ty` and `‵ t`.
   It needs the generic `Ty` from §1a, otherwise it inherits the MLIR
   scalar set. This is the main blocker, and it is shared with the
   free-category extraction.
2. **Make forward mode first-class.** `T` exists only as the
   specification that `R` is proved against, inside
   `AD.Reverse.Correct`. Give it its own module (`AD.Forward`), with
   its own statement that it is functorial and is the derivative
   (`AD.Reverse.Deriv`'s theorem), and state the `R`/`T` relation once.
   Mixed and higher-order modes fit the same shape.
3. **Split proof obligations by what they need.**
   - Transposition (`Correct`): needs a semiring and inner products,
     so only stdlib and agda-categories.
   - Derivatives (`Deriv`): needs `IsDerivative`, so agda-reals.
   Keep them in separate modules so the smaller dependency stays
   small.
4. **Split `Semantics.Lawful`.** `LawfulDeriv` and `LawfulTies` belong
   with the AD library's scalar examples. `LawfulReal`/`LawfulMax`
   mention float scalars through `Rs ops s` and the oracle, so they
   stay here.
5. **Keep the deviations here.** The IEEE issues (§1.8: skipped
   `0 · y`, `−0 + 0`) concern emission, not the transformation.
   `Rᵒ`'s comments should be rewritten to say what is true of the
   transformation, and point to the project for the float caveats.

### What stays with agda-MLIR

`AD.Body*`, `AD.Full*`, `AD.Body.Deriv.Prim`, `AD.Full.Deriv.Max`:
they are instances for `Signature.Arith/Real/Cmp/Linalg` and use
`Linear.*`. The scalar layer (`AD.Body*`) could later move to an
`examples` package in the AD library, if the scalar signature itself is
made independent of MLIR types.

### What it buys

- AD can be reasoned about, and its proofs checked, without the MLIR
  pipeline.
- Other backends and other signatures can reuse it.
- The smaller library has a better chance of staying inside the 4 GB
  and 60 s per-module limits.
- It gives agda-categories users reverse derivative categories over a
  free cartesian category, which as far as I know the ecosystem lacks.

## 4. Not good candidates

- Codegen, the MLIR emitter and CSE, `Driver`, `runtime`: specific to
  this project and to the MLIR syntax of the pinned LLVM release.
- `Signature.*`, `NN.*`, `Testing.*`: the application layer.
- `Semantics.Float`: models floats, the opposite of agda-reals'
  purpose.
- `NN.Random`: the RNG is deliberately lawless; the long-term plan is a
  QBS library, so it is not ready to publish.

## 5. Suggested order

1. Offer the staged lemmas of UPSTREAM.md to agda-reals, after asking.
2. Parameterise `Syntax.Ty` over base types inside this repository
   (§1a); everything else is unaffected if it is done right.
3. Extract the free cartesian category (§1a).
4. In this repository, split `AD.Reverse*` into transposition and
   derivative modules and add `AD.Forward` (§3). Then extract the
   generic AD layer on top of the free category.
5. Offer the derivative rules (§2) to agda-reals, after asking.
6. Consider the `Linear` core (§1c) last.

Steps 3 and 4 produce the two libraries this project would then consume,
as it consumes agda-reals now.
