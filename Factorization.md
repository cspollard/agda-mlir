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
- Generic in the signature. Depends only on stdlib and agda-categories,
  not on tensors, MLIR or reals.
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

## 2. Contributions to agda-reals

- **`Algebra.Ordered.Lemmas`**: `pos⇒#0`, `nonneg+pos`, `pos+nonneg`,
  `nonneg+nonneg`, `*-cancelʳ`. Already marked as upstream candidates in
  the file and in PLAN.md. The easiest contribution; upstreaming it
  deletes a local module on the next submodule bump.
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

Layers, by what they depend on:

| Layer | Modules | Depends on |
|---|---|---|
| Generic | `AD.Reverse`, `AD.Reverse.Correct`, `AD.Reverse.Deriv` | `Syntax.{Free,Sig,Ty}`, `Syntax.Free.Universal` only |
| Scalar primitives | `AD.Body`, `AD.Body.Correct`, `AD.Body.Deriv`, `AD.Body.Deriv.Prim` | `Signature.{Arith,Real}`, `Semantics.{Reference,Lawful}`, agda-reals |
| Tensor primitives | `AD.Full`, `AD.Full.Correct`, `AD.Full.Deriv`, `AD.Full.Deriv.Max` | the above, plus `Signature.{Cmp,Iota,Linalg,Full}`, `Linear.*` |

- **Generic layer.** It takes the left-additive structure of the base
  types and each generator's reverse derivative as parameters. It
  proves the reverse derivative is the transpose of the forward
  derivative wherever the program is defined (`AD.Reverse.Correct`),
  and a derivative result (`AD.Reverse.Deriv`). This is the part worth
  extracting: "reverse derivative categories (Cockett et al.) over a
  free cartesian category, with correctness theorems", usable with any
  signature.
- **Forward mode.** The forward derivative `T` already exists inside
  `AD.Reverse.Correct` as the specification that `R` is proved against.
  An extracted library should make forward mode a first-class
  transformation, with the derivative-categories statement that `T` is
  the true derivative, so forward, reverse and their relationship are
  stated once. Higher-order and mixed modes fit the same shape.
- **Primitive layers.** They are instances: one rule and one
  obligation per generator. They stay with the project's signatures
  (or in an examples package of the AD library for the scalar
  signature).

Obstacles to extraction:

- The symbolic-zero variant `Rᵒ` and its comments are tuned to this
  project's emission and IEEE concerns (§1.8 deviations). Keep the
  deviation discussion with the project; the transformation itself is
  generic.
- `AD.Reverse.Deriv` pulls in agda-reals (`IsDerivative`). The AD
  library would depend on agda-reals, which is fine, but the
  derivative-correctness layer should be separate from the
  transposition layer so the latter needs only agda-categories.
- Lawful-scalar records (`Semantics.Lawful`) mix concerns: the
  derivative-related ones (`LawfulDeriv`, `LawfulTies`) belong with the
  AD library, the float and codegen-facing ones do not.

What it buys: AD can be reasoned about, and its proofs checked, without
the MLIR pipeline; other backends could reuse it; and the type-checking
budget (4 GB, 60 s per module) is easier to meet for a smaller
library.

## 4. Not good candidates

- Codegen, the MLIR emitter and CSE, `Driver`, `runtime`: specific to
  this project and to the MLIR syntax of the pinned LLVM release.
- `Signature.*`, `NN.*`, `Testing.*`: the application layer.
- `Semantics.Float`: models floats, the opposite of agda-reals'
  purpose.
- `NN.Random`: the RNG is deliberately lawless; the long-term plan is a
  QBS library, so it is not ready to publish.

## 5. Suggested order

1. Upstream `Algebra.Ordered.Lemmas` to agda-reals.
2. Extract the free cartesian category (§1a).
3. Extract the generic AD layer (§1b / §3) on top of it, adding
   forward mode as a first-class transformation.
4. Offer the derivative rules (§2) to agda-reals, after asking.
5. Consider the `Linear` core (§1c) last.

Steps 2 and 3 are the two libraries this project would then consume,
as it consumes agda-reals now.
