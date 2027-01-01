# agda-MLIR — Architecture & Active Roadmap

An Agda DSL whose **definition is categorical**. Programs are morphisms of a
free cartesian category over an open signature of primitive operations. Every
interpretation—reference semantics, MLIR code generation, automatic
differentiation, and equational rewrites—is a **functor** induced by the free
category's universal property, and is proven functorial.

Targets are machine learning, data analysis, statistical inference, and
scientific forward models compiled to native CPU and GPU code through MLIR
(LLVM 23.x and IREE), with verified gradients over abstract scalars.

This document is the **single consolidated plan and roadmap** for the
repository: architecture and IEEE deviations (§1), categorical semantics and
verification gaps (§2), lowering control and performance roadmap (§3), active
unfinished work, factorization, and parked items (§4), and current status (§5).
Completed milestone logs live in git history.

---

## 1. Architecture

```
               Signature Σ  (typed generators: arith, math, linalg, iota, raw, …)
                     │
                     ▼
          Free cartesian category  𝓕 Σ  (quotiented by an equational theory)
          — an agda-categories Category with setoid equality
                     │
   universal property: interpret generators ⇒ unique structure-preserving functor
        ┌────────────┼─────────────────┬──────────────────────┐
        ▼            ▼                 ▼                      ▼
   ⟦_⟧ᴿ : 𝓕Σ ⇒ Set   emit : 𝓕Σ ⇒ Code   D⃗ : 𝓕Σ ⇒ Σ_C L         rewrites = oriented
   param. over       (SSA blocks up     D⃖ = ᵀ ∘ D⃗ (rev AD,    theory axioms proven
   RawSemiring R;    to dataflow ≈)     CHAD dagger category)  sound once
   laws over lawful R
        │                  │
        ▼                  ▼
   test oracle (Float)   .mlir → transform schedule / IREE → LLVM / Metal / NVVM / ROCDL
   proofs (abstract R)
```

### 1.1 Syntax is a free category over a signature

- `Ty` is the object-language types: scalars (`i1`, `i32`, `i64`, `index`,
  `f32`, `f64`), and tensors with static `Prod` shapes. Objects `Obj` are
  binary trees built from `𝟙`, `‵ Ty`, and `_×_`.
- A **signature** `Σ : Obj → Obj → Set` lists typed generators. Signatures are
  open and compose via `_⊕_`.
- `𝓕 Σ` (`Syntax.Free`) is the free cartesian category on `Σ`, quotiented by
  a first-class equational theory `Th` (`Syntax.Free.Quotient`).
- **Universal property** (`Syntax.Free.Universal`): given a target
  `CartesianCategory` `𝒟` and an interpretation of base types and generators
  satisfying `Th`, there is a unique strictly cartesian functor `⟦_⟧F : 𝓕 Σ → 𝒟`.
- Surface syntax (`Surface.Linalg`, `Surface.Full`, `Syntax.Term`) elaborates
  named terms into `𝓕 Σ` (`Syntax.Term.Sound`).

### 1.2 Interpretations are functors

| Functor | Target category | Key theorem |
|---|---|---|
| `⟦_⟧ᴿ` reference | `Set` (`Semantics.Reference`) | Functorial over `RawSemiring`; laws over `LawfulReal` / `LawfulDeriv` / `LawfulTies` |
| `emit` codegen | `Code` (`Codegen.Category`, SSA blocks up to dataflow equality) | `Codegen.Correct` (`correct`) and `Codegen.CSE` (`cse-correct`) |
| `D⃗` / `D⃖` AD | `Σ_C L` and `Σ_C L^op` (`Syntax.Lin.*`, CHAD dagger category) | `AD.Full.Lin.EmitCorrect` (`rev-adjointᵉ`), `AD.Full.Deriv` (`reverse-deriv`), `AD.Full.EndToEnd` (`compiled-gradient`) |
| rewrites | `𝓕 Σ → 𝓕 Σ` (`Syntax.Free.Rewrite`, `Syntax.Free.Share`) | Soundness from oriented theory axioms (`share-≈`, `dot-fuseˢ`) |

### 1.3 Tensors are Naperian containers

- A tensor of static shape `S : Prod` with entries in `A` is a function
  `P S → A` (`Linear.Prod`, `Semantics.Tensor`), a representable (Naperian)
  container.
- Reindexing maps (`Linear.Index`, `Linear.Index.Affine`) are container
  morphisms (`P T → P S`), emitted as MLIR `affine_map`s.
- Pure tensor ops emit value-semantics `linalg.generic` on static
  `tensor<...>` types with explicit `parallel` vs. `reduction` iterators,
  forming the compilation boundary for CPU, OpenMP, upstream GPU, and IREE
  lowering.

### 1.4 Effects: free monads and Freyd structure

- `Syntax.Prog` defines effectful programs `Prog H Γ B` in context `Γ` with
  `H` scoped file handles: pure return (`ret`), I/O commands (`call`), sharing
  (`share`), pure parallel loops (`parFor`), and scoped control flow (`for`,
  `if`, `while`, `withFile`).
- The first-order fragment (`ret`, `call`, `share`) is proved isomorphic to
  `Data.Container.Indexed.FreeMonad` (`Syntax.Prog.FreeMonad`).
- With `ret`, `pre`, `_>=>_`, and `keep`, `Prog` forms a Freyd category over
  `𝓕 Σ`; `Semantics.Prog` proves the interpretation functorial into the
  meta-level `IO` free monad (`Semantics.IO`). `while` is fuel-bounded in the
  reference semantics (`--safe`).

### 1.5 Raw MLIR escape hatch

- `Signature.Raw` embeds unchecked MLIR text behind a typed boundary.
- `Signature.Defined` pairs raw MLIR with a semantic specification body so
  proofs remain available where specified.

### 1.6 Toolchain

- Pinned LLVM/MLIR 23.x (`mlir-opt`, `mlir-translate`, `opt`, `llc`, `clang`)
  and optional IREE (`iree-compile`, `iree-run-module`).
- C runtime shim (`runtime/rt.c`: CSV and raw binary tensor I/O, `memrefCopy`).
- Standalone C-ABI kernels (`llvm.emit_c_interface`) have no `@main` and no
  `rt_*` stdio dependencies.

### 1.7 Engineering constraints

(Binding rules and pre-commit checklist in [docs/STYLE.md](docs/STYLE.md);
performance practice in [docs/PERFORMANCE.md](docs/PERFORMANCE.md).)

- Every module except `Driver.Main` is `--without-K --safe`.
- No `with`, no `rewrite`, no instance arguments (`instance`, `⦃ … ⦄`), no
  postulates, and no holes.
- Type-checking fits in 4 GB heap (`+RTS -M4G`), checked one module per
  process (`scripts/check-each.py`), every module under 60 s (`make profile`).
- Proofs are over abstract scalars (`agda-reals`); Agda `Float` is a lawless
  test oracle only. Every known deviation from IEEE 754 is listed in §1.8.

### 1.8 Floating point: where we deviate from IEEE 754

Every theorem is stated over abstract lawful scalars (agda-reals'
ordered Heyting fields, `Semantics.Lawful`); IEEE floats satisfy those
laws only up to rounding. Beyond that general caveat, these are the
known, deliberate deviations. Keep this list current: a change that
adds one should add an entry.

*Partial operations (what the proofs say nothing about).*
- `÷` is total, and constrained only for divisors apart from 0; `ln`
  only for positive arguments; `√` only for nonnegative arguments
  (`√-nonneg`, `√-square`). IEEE's ±∞ and NaN at 0 or below (√: NaN
  below 0) are outside every theorem. AD correctness carries these as
  domain hypotheses (`Def`: `sqrt` needs `0 < x`, its derivative
  `1/(2√x)` being undefined at 0), never as assumptions. `sin` and
  `cos` are unconstrained by the transpose theorems; the derivative
  theorems (`AD.Body.Deriv`) assume agda-reals' `IsTrig` of them, and
  `√-cong` (`LawfulDeriv`), which floats satisfy up to rounding.
- `⊔` (emitted `arith.maximumf`) and `[x ≥ y]` (`arith.cmpf uge`) are
  constrained away from ties (`LawfulReal`). Where a theorem assumes
  `LawfulTies` (the max-reduction derivatives, `UAT.Link`), `⊔` is
  also the least upper bound at ties and `[x ≥ y]` is 1 there:
  `maximumf` returns one of its arguments, and its +0 for (−0, +0) is
  equal to both in a model. NaN, and the sign of a zero, are outside
  every theorem.
- Proofs know nothing of ±∞, NaN, signed zeros, subnormals or overflow.
- Integer bit operations (`xori`, `shrui`, `shli`, `remui`; RNG)
  are exact, with wrap-around, and `uitofp` rounds as IEEE does (the
  oracle rounds to 24/53 bits, ties to even): no deviation. But a shift
  by at least the width is poison and `remui` by 0 undefined in MLIR;
  the oracle's values there (0, the dividend) are arbitrary, and the
  semantics (lawless `BitOps`) says nothing about them.
- The data-dependent gather (`Signature.Iota.gather`, out (y, z) =
  x (idx y, z)) clamps an index outside [0, n] (n + 1 rows) to n,
  reading it unsigned (negative i32/i64 values clamp to n too): the
  emitted body computes `arith.minui (index_castui idx, n)` before its
  `tensor.extract`, because MLIR's `tensor.extract` out of range is
  undefined behaviour, and the oracle (`clampᵇ`) does the same. The
  semantics reads an integer as a position only through the lawless
  `BitOps.clampᵇ`, so no theorem says anything about out-of-range (or
  in-range) indices. The values gathered are copied exactly.
- A float-to-integer cast (`Signature.Cmp.cast`, `arith.fptosi`) truncates
  toward zero; for NaN, ±∞ or a value outside the integer type MLIR's
  result is poison. The semantics (lawless `CmpOps`) says nothing about it.
  A cast to `i1` is the truncation modulo 2 through `i64` (so the range is
  that of `i64`), as the oracle computes it.

*Automatic differentiation.*
- The derivative of `select (c , x , y)` is `m·dx + (dy − m·dy)` with
  `m` the 0/1 mask of `c` (likewise the cotangents): both branches'
  derivatives are computed, so an infinite or NaN derivative in the
  branch not taken gives NaN (0 · ∞). `max` has the same property.
- At ties, `max`'s derivative is a choice: in a scalar body both
  operands get the cotangent (`[x ≥ y]`); `ge`'s derivative is 0.
  A max reduction (max pooling included) shares its cotangent equally
  among the maximisers in each fibre (`AD.Share`). The share is computed
  in floats: 1/k is not exact for every k, and the shares may not sum to
  exactly 1. An all-NaN fibre has no maximiser and gets 0 (the divisor is
  at least 1). Frameworks differ at ties: max pooling there usually gives
  one entry the cotangent.
- A window read's cotangent (`scatterᵃ`) is accumulated in the order of
  the emitted loops, not the order of the reference semantics' sum;
  float results differ in the last bits.
- A bounded scan's reverse sweep (`Signature.Scan.scanRev`) accumulates
  parameter cotangents backward from step `n - 1` down to `0`, matching
  the emitted `scf.for` loop rather than forward summation order; float
  results differ in the last bits.
- Symbolic zeros: in `grad`, a zero cotangent is not propagated, so
  computations such as `0 · y` are skipped. They are 0 for finite `y`
  but NaN in IEEE for `y = ±∞` or NaN, so where IEEE gradients would be
  NaN ours may be finite. Removing `x + 0` is exact except for `x = −0`
  (IEEE gives `+0`). `Syntax.Lin.Simplify` drops the literal `0ˡ` from
  the transpose of the tangent (`0ˡ ∘ f`, `f ∘ 0ˡ`, `f + 0ˡ`,
  `⟨ 0ˡ , 0ˡ ⟩`, `[ 0ˡ , 0ˡ ]`) and its fusion rules drop `x + 0`.
- For scalar bodies (`AD.Body.Deriv`) and tensor programs (`AD.Full.Deriv`),
  the forward derivative `T` is proven to be the true derivative along
  paths where the domain conditions hold uniformly and max reductions
  satisfy `UniformMax` (every entry stays strictly below or equal to the
  maximum throughout the interval), with `LawfulTies` assumed. The model's
  `−∞` is an ordinary scalar in an ordered field, so a max reduction is
  only claimed where its maximum lies above it. Where tied entries cross,
  equal sharing is a choice, not a derivative (even where the whole
  program is shift-invariant and differentiable, e.g. stable softmax).

*Elementary functions (`math.*` lowering).*
- `math.exp`, `math.log`, `math.sin`, `math.cos`, `math.sqrt`, `math.tanh`,
  `math.log1p`, `math.expm1`, `math.absf`, `math.erf`, `math.floor`,
  `math.ceil`, `math.powf` and `math.atan2` are lowered by
  `--convert-math-to-libm --convert-math-to-llvm` to platform libm calls
  (or hardware instructions via `opt -O3` for `sqrt`, `fabs`, `floor`, `ceil`).
  No polynomial approximation and no vector library are used. libm's
  functions are not correctly rounded (< 1 ulp, not ≤ 0.5), so results
  depend on the platform's libm. For `math.erf`, the oracle
  (`Semantics.Float`) uses a pure Agda non-alternating series / continued
  fraction accurate to ~1e-16; `math.log1p` and `math.expm1` use
  stabilized double-precision formulas in the oracle.
- For `scatterAdd` (`Signature.Iota`), entries mapping to the same output
  index are accumulated by a pure `linalg.generic` reduction over `Y`
  with masked `arith.select` (and out-of-range unsigned indices clamp to
  `n`, matching `gather`).
- Under IREE (`make test-iree`), `f64` inputs/outputs are demoted to `f32`
  by default (required on Apple Silicon Metal GPUs, which lack hardware
  `f64`).
- Box–Muller at f32 takes `u₁` on a grid of `2⁻²⁴`, so normal samples are
  truncated at `|z| ≤ √(48 ln 2) ≈ 5.77` (f64: `8.57`); `2π` is the float
  nearest to it.

*Activation functions (`Surface.Derived`).*
- `logistic`: `exp (−x)` overflows to `+∞` for `x < −88.7` (f32), giving 0,
  and `1 + exp (−x)` rounds to 1 for `x > 16.6` (f32; `36.7` at f64).
- `tanh` (the derived combinator `1 − 2 / (exp (2x) + 1)`): cancels for
  `|x| < 1e-3`; native `math.tanh` is also available.
- `softplus` (`max (x, 0) + ln (1 + exp (−|x|))`): `1 + exp (−|x|)` rounds
  to 1 for `|x| ≳ 16.6` (f32); `softplusAccurate` uses `log1p`.
- `ELU`: `exp y − 1` cancels for `|y| ≪ 1`; `eluAccurate` uses `expm1`.
- `SiLU`: inherits `logistic`'s tails (`x · 0 = −0` for `x < −88.7`).
- Leaky ReLU and ELU slopes `(p / q)` are rounded in the scalar type.

*Layer normalisation (`NN.LayerNorm`).*
- `ε = 1 / 100000` is rounded in the scalar type; variance uses no Bessel
  correction, and mean/variance are summed in emitted reduction order.

*Compilation (rewrites below the verified layer).*
- No `fastmath` flags are emitted, so MLIR's folding respects IEEE.
- Code is compiled with `llc -fp-contract=fast` (`test/cc.sh`): `a·b + c`
  becomes a fused multiply-add with one rounding.
- Fusion, tiling and vectorisation (`runtime/linalg.transform.mlir`,
  `runtime/linalg-par.transform.mlir`, `runtime/linalg-gpu.transform.mlir`)
  keep each contraction's reduction in its original sequential order; any
  future parallel/split-K reduction must be opt-in and recorded here.
- `-mcpu=native`: executables are tuned to the host.

*Testing.*
- The oracle (`Semantics.Float`) computes f32 programs in double
  precision, so f32 tests compare with tolerances; CSV data are read with
  correct rounding (matching `strtof`/`strtod`).

---

## 2. Categorical Semantics & Verification Gaps

The categorical semantics are **complete for the first-order, pure,
static-shape core** (free cartesian category + equational theories, CHAD
dagger-category AD, SSA block codegen, and Freyd-category reference semantics
for `Prog`). They are **incomplete** at the following boundaries:

1. **No pure iteration / trace / feedback structure.**
   Loops (`for`, `while`, `parFor`) exist only as scoped operations in
   `Syntax.Prog`, not in `Syntax.Free`. Consequently, **AD stops at the pure
   category** and cannot differentiate through loops (ODE/PDE time-stepping,
   HMC/leapfrog, RNNs, or training loops).
2. **No coproducts (distributive structure) or exponentials in the pure category.**
   Pure `Obj` has only `𝟙`, base types, and `_×_`. Branching is either
   value-level `select` (evaluating both branches) or effectful `Prog.if`.
   Point-dependent AD fibres (Stage 6) and higher-order combinators are
   absent.
3. **No verified codegen category/functor for `Prog`.**
   Unlike pure `Codegen.Category` + `Codegen.Correct`, `Codegen.Prog` emits
   MLIR text directly in a state-and-output monad with no effectful block IR
   and no correctness proof ([docs/TRUST.md](docs/TRUST.md)).
4. **Implicit monoidal shape structure and `≡` vs. `≈` in rewrites.**
   Shapes (`Linear.Prod`) and `map`/`reduce` are not formalized as a monoidal
   category with strong functors. Separately, `AD.Full.Theory` compares
   values by `≡` rather than `≈`, which blocks algebraic simplifications such
   as `x + 0 ≈ x` on abstract scalars (leaving single-reader zero-axis
   `scatterᵃ` sums unfused in `Syntax.Free.Share`).
5. **No higher-order / nested tensor AD or differential-category semantic target.**
   Second-order AD of tensor programs (kernel generators with bodies) and an
   abstract differential-category semantic target are parked (§4.6).
6. **Classical decidability & MLIR/LLVM trust boundary.**
   `Semantics.Model.Reals` and `Semantics.Model.Bishop` assume decidable `<`
   on the reals (needed for the discontinuous `≥`/`select` laws). Proofs stop
   at SSA blocks—nothing formally relates printed MLIR text, transform
   schedules, or LLVM passes to the reference semantics.
7. **Unproven higher-level training/model properties.**
   - `NN.Loop.program` is not proven to implement iterated SGD/Adam on the
     semantic loss.
   - No gradient theorem is stated for `NN.Transformer` (MLP and CNN are
     proven).
   - `NN.Random` is intentionally lawless (long-term direction: a QBS library).

---

## 3. Lowering Control & Performance Roadmap

Today, lowering control is **coarse-grained and lives mostly outside Agda**:
Agda controls pure verified rewrites (`fuse`, `mfuse`, `fuseˢ`, `cseC`),
entry-point kind (`@main` vs. C-ABI `kernel`), and outer `parFor`
(`scf.forall`); everything else is selected via fixed `Makefile` pipelines
and three static Transform Dialect files (`runtime/linalg.transform.mlir`,
`runtime/linalg-par.transform.mlir`, `runtime/linalg-gpu.transform.mlir`) or
black-box `iree-compile` flags.

**Concrete lowering-control gaps to address:**

1. **No per-op or per-program schedule control from Agda.**
   Tile sizes (4×16 register tiles, 64/16 OpenMP chunks, 16×16 GPU blocks),
   loop interchange, vectorization, and parallelization thresholds are
   hardcoded in external `.transform.mlir` files. Agda cannot attach schedule
   attributes or emit per-program transform sequences.
2. **Narrow pattern matching with silent scalar fallback.**
   The transform schedules match only 4 contraction patterns by
   `(iterator_types, agda.out)` (3D matmul, 5D dense, 7D conv, 7D conv weight
   grad) and explicitly skip `scatterᵃ`. Any other contraction (e.g., batched
   matmul in attention, 1D/3D conv, general einsum) **silently falls back to
   scalar loops**. There is no schedule coverage check
   ([docs/PERFORMANCE.md](docs/PERFORMANCE.md)).
3. **Minimal upstream GPU schedule.**
   `runtime/linalg-gpu.transform.mlir` only tiles 3D/5D contractions into
   16×16 blocks/threads: no shared-memory promotion, no warp/split-K
   reductions, no epilogue fusion into GPU kernels, and no host/device buffer
   transfer orchestration in `Codegen.Prog` (so IREE is currently the only
   turnkey GPU path).
4. **Opaque bufferization and memory layout.**
   `--one-shot-bufferize` + `--buffer-deallocation-pipeline` owns all
   allocations; there is no control over buffer reuse, in-place mutation,
   workspace pre-allocation, memory spaces, or tensor packing (e.g., CNN
   inference allocates 216 MB for the conv output).
5. **No per-op floating-point or reduction-order control.**
   Reductions are always strictly sequential (no opt-in split-K / parallel
   reduction), while `llc -fp-contract=fast` is applied globally in
   `test/cc.sh` rather than per-op.
6. **Remaining single-core performance items (M7).**
   Small elementwise ops between matmuls, remaining scalar loops in CNN
   training, and closing the 6–7% training gap from `ltrans ∘ lgather`
   generator-level fusion.

---

## 4. Active Roadmap & Unfinished Work

Ordered by leverage. All work follows [docs/STYLE.md](docs/STYLE.md).

### 4.1 Differentiable Bounded `scan` & Domain Libraries *(Next)*

1. **Pure differentiable bounded `scan n`:**
   - Add a pure bounded iteration primitive `scan n` over static `Prod`
     shapes, storing its static-length trajectory tape (`ι n ⊗ S`) for
     reverse-mode AD and propagating tangents in forward mode.
   - Prove soundness over abstract reals (`AD.Full.Lin.*`, `AD.Full.Deriv`).
   - Closes the highest-leverage categorical gap (pure iteration + AD through
     loops).
2. **Dense linear algebra (`cholesky`, `trsm`):**
   - Implement via bounded `scan` (verified semantics automatically) or as
     runtime-backed primitives with analytical VJPs.
3. **Domain showcase modules** (alongside `src/NN/`):
   - **`Stats`**: Normal / Gamma / Dirichlet / Multivariate Normal
     log-densities (plus `lgamma`/`digamma` if needed), Cholesky, and an
     HMC/leapfrog sampler with verified gradients.
   - **`Sim` / `Forward`**: An RK4 ODE integrator and a 2D PDE stencil
     forward model (`pad` + `scan`) with adjoint sensitivities, checked
     against NumPy/SciPy.

### 4.2 Lowering Control & Schedule Coverage

1. **Schedule coverage check:**
   - Add a CI/test check that inspects post-schedule IR and flags any
     contraction `linalg.generic` that fell through unscheduled to scalar
     loops (with an explicit allowlist such as `scatterᵃ`).
2. **Batched matmul & attention scheduling:**
   - Add schedule rules for 4D batched contractions (multi-head attention,
     batched linear layers) on CPU, OpenMP, and GPU.
3. **Agda-driven schedule annotations & emitted transform sequences:**
   - Allow pure programs or kernels to carry typed schedule hints (tile
     sizes, parallelization threshold, opt-in split-K reduction, target
     profile) emitted as MLIR attributes and/or a companion
     `transform.named_sequence` alongside the module.
4. **Memory & bufferization control:**
   - Explore buffer reuse / in-place destination passing and host/device
     offload orchestration for `Codegen.Prog`.
5. **Upstream GPU schedule upgrades:**
   - Shared-memory promotion, epilogue fusion into `gpu.launch`, and opt-in
     warp reductions (recorded in §1.8 when added).

### 4.3 Verification & Trust Gaps

1. **Effectful block IR & correctness proof for `Codegen.Prog`:**
   - Introduce an effectful block category and prove `Codegen.Prog` sound
     against `Semantics.Prog`, closing the primary remaining gap in
     [docs/TRUST.md](docs/TRUST.md).
2. **Higher-level correctness theorems:**
   - Prove that `NN.Loop.program` computes iterated SGD / AdamW on the
     semantic loss.
   - Prove a gradient theorem for `NN.Transformer` (analogous to
     `NN.MLP.Deriv` and `NN.CNN.Deriv`).
   - Stretch (M8): translation validation or a denotational model for the
     emitted MLIR subset.
3. **Algebraic rewrites up to `≈`:**
   - Generalize `AD.Full.Theory` / `Syntax.Free.Share` to respect `≈` so
     `x + 0 ≈ x` can eliminate remaining single-reader zero-axis `scatterᵃ`
     sums.

### 4.4 Standalone Library Factorization & Upstreaming

What can leave this repository as reusable libraries or upstream PRs:

1. **Upstream to `agda-reals`** (tracked in agda-nn's
   [UPSTREAM.md](https://github.com/cspollard/agda-nn/blob/main/UPSTREAM.md)):
   - Offer agda-nn's staged `Upstream.*` lemmas in per-module batches (after
     asking).
   - Discuss lattice hypotheses behind `LawfulDeriv` / `LawfulTies` and the
     general `IsDerivative` rules in `AD.Body.Deriv.Prim`.
2. **Parameterize `Syntax.Ty` over base types:**
   - Decouple `Syntax.Ty` from MLIR scalars and `Linear.Prod` tensors; pass
     base types (and "has a tangent" for AD) as parameters.
3. **Extract the free cartesian category library:**
   - `Syntax.{Sig,Ty,Free,Free.*,Term,Term.Sound}` (depends only on stdlib
     and `agda-categories`; decide whether `Syntax.Prog` moves with it).
4. **Extract the generic CHAD AD library:**
   - `AD.Model*`, `Syntax.Lin.*`, `AD.Tan`, `AD.Lin.*` (and decide whether
     bundle `AD.Forward` comes along). Split `Semantics.Lawful` so
     transposition needs only semiring + inner products and derivatives need
     `agda-reals`.
5. **Consider extracting the `Linear` core last:**
   - `Linear.{Shape,Sum,Prod,Lin,Index,Index.Affine,Reindex}`, leaving
     einsum/window machinery in `agda-mlir`.

### 4.5 Reach, Ergonomics & UAT Follow-ups

- **Documentation & outreach:** Write a tutorial (unblocked) and a paper
  building on [docs/TRUST.md](docs/TRUST.md).
- **Models & training:** Run AdamW on CNN and Transformer models.
- **Authoring ergonomics:** `block` as the monad's bind and names in
  context-generic helpers.
- **UAT link for GELU:** Now that native `math.erf` and `Surface.Derived.gelu`
  exist, link `gelu` in `UAT.Link.Activations` once `agda-nn` / `agda-reals`
  has an abstract `erf` witness. (Other open UAT items live in agda-nn's
  [UAT.md](https://github.com/cspollard/agda-nn/blob/main/UAT.md).)

### 4.6 Parked Items & Non-Goals

*Parked (each requires its trigger before starting):*

| Item | Trigger |
|---|---|
| Stage 4: kernel generators with bodies (nested tensor AD) | Second derivatives of tensor programs are needed, or adding a tensor primitive becomes too costly |
| Stage 2b: fused libm intrinsics in AD forward pass | First fused libm op is wanted in a gradient's forward pass |
| Generator-level fusion `ltrans ∘ lgather` | Closing the 6–7% training gap to the retired hand-written reverse mode matters |
| Coproducts in `Syntax.Free` & Stage 6 point-dependent AD fibres | Pure branches that must not both run are needed |
| Exponentials in `Syntax.Free` | Higher-order combinators Agda's own functions cannot express (only with defunctionalisation) |
| Abstract differential-category semantic target | Stage 6 is started |
| Explicit monoidal category of shapes | A measured program would gain rewrites MLIR does not already do |
| Dropout | A benchmark/model that needs it |

*Non-goals (for now):*

- **Dynamic shapes (`tensor<?xf32>`):** Static `Prod` shapes are woven
  through `Linear.*`, `Semantics.Reference`, `AD.*`, and the transform
  schedules; use static-shape specialization for now.
- **First-class `sparse_tensor` dialect:** Breaks the Naperian container
  model (`P S → R`); use dense tensors + `gather`/`scatterAdd` COO index
  lists.
- **Low-level GPU dialect (`gpu.launch`, shared memory, barriers) in Agda syntax:**
  Belongs in MLIR lowering/schedules, not the verified source DSL.

---

## 5. Status

Current state of the repository (all modules except `Driver.Main` are
`--without-K --safe`; checked via `make check` and `make docs-check`):

- **Core syntax & semantics:** Free cartesian category with equational
  theories (`Syntax.Free`, `Syntax.Free.Universal`, `Syntax.Free.Rewrite`,
  `Syntax.Free.Share`), named front ends (`Syntax.Term`, `Syntax.Prog.Term`),
  effectful programs (`Syntax.Prog`, `Syntax.Prog.FreeMonad`,
  `Semantics.Prog`), and reference semantics (`Semantics.Reference`,
  `Semantics.Float`, `Semantics.Lawful`, `Semantics.Model.Reals`,
  `Semantics.Model.Bishop`).
- **Primitives:** `Signature.Arith`, `Signature.Real` (including 9 native
  `math.*` ops: `tanh`, `log1p`, `expm1`, `absf`, `erf`, `floor`, `ceil`,
  `powf`, `atan2`, plus integer bit ops), `Signature.Cmp`, `Signature.Linalg`
  (maps, reductions, windows, convolutions), `Signature.Iota` (`gather`,
  `scatterAdd`, `slice`, `pad`, `concat`, `reshape`), `Signature.Raw`,
  `Signature.Defined`, and raw binary tensor I/O (`writeBinT`, `readBinT`).
- **Automatic differentiation:** CHAD-style forward `D⃗` and transposed
  reverse `D⃖` over `Syntax.Lin.*`; `grad` emits `Rᵉ` followed by `fuseˢ`
  (`AD.Select`, `AD.Full.Lin.Emit`). Proved adjoint (`AD.Full.Lin.EmitCorrect`)
  and equal to `agda-reals`' `IsDerivative` up to CSE'd SSA blocks
  (`AD.Full.Deriv`, `AD.Full.EndToEnd`, `NN.Loss.Deriv`, `NN.MLP.Deriv`,
  `NN.CNN.Deriv`). Stratified bounded `scan n` (`Signature.Scan`,
  `Σˢ = Full ⊕ Scan`) adds inline `scf.for` trajectory-tape forward and
  reverse sweeps (`scan`, `scanRev`), with CHAD reverse AD (`AD.Scan.Lin.*`),
  derivative soundness (`AD.Scan.Deriv`), end-to-end compiled-gradient
  correctness (`AD.Scan.EndToEnd.compiled-gradient`), and oracle/finite-difference
  testing (`make test-scan`).
- **Models & UAT:** `NN.Layer`, `NN.MLP`, `NN.CNN`, `NN.Set`, `NN.Graph`,
  `NN.LayerNorm`, `NN.Attention`, `NN.Transformer`, `NN.Adam`, `NN.Loop`,
  `NN.Classify`, `NN.Random`. Universal approximation theorems live in the
  pinned `lib/agda-nn` submodule and transfer to compiled models via
  `UAT.Link`.
- **Codegen & backends:** Verified pure SSA codegen (`Codegen.Category`,
  `Codegen.Functor`, `Codegen.Correct`, `Codegen.CSE`), MLIR text emission
  (`Codegen.Emit`, `Codegen.Prog`), standalone C-ABI kernels (`make test-kernel`),
  single-core (`runtime/linalg.transform.mlir`) and multi-core OpenMP
  (`runtime/linalg-par.transform.mlir`, `make test-par`, `make bench-par`)
  CPU pipelines, upstream MLIR GPU lowering to NVVM PTX and ROCDL AMDGPU ISA
  (`runtime/linalg-gpu.transform.mlir`, `make test-gpu`), pure parallel
  `parFor` (`scf.forall`), and IREE backend execution verified on Apple
  Silicon Metal and `local-task` CPU (`make test-iree`).
- **Verification & CI:** Pinned LLVM/MLIR 23.x, Agda 2.7.0.1, `Dockerfile`,
  and GitHub Actions workflows (`.github/workflows/check.yml`,
  `.github/workflows/test.yml`).
