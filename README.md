# agda-MLIR

An Agda DSL whose definition is categorical, compiled to native code
through MLIR.

- **Programs** are morphisms of a free cartesian category over a
  signature of primitives: arithmetic, `linalg` contractions, maps and
  reductions, windows, I/O effects, and raw MLIR.
- **Interpretations are functors** given by the universal property:
  the reference semantics, MLIR code generation, and reverse-mode
  automatic differentiation. Each is proven to have the property it
  needs (functoriality, codegen correctness, AD correctness). It is
  also proven that AD's tangents are the true derivatives (agda-reals'
  `IsDerivative`), for scalar bodies and tensor programs alike, so the
  computed gradient is the true gradient, on the domain and away from
  ties of max. This includes the MNIST cross-entropy loss
  (`NN.Loss.Deriv`). (Being ported: these theorems are stated for the
  earlier reverse mode `Rᵒ`; the emitted `grad` is proved adjoint to the
  tangent map, and the restatement for it is [ADPlan.md](ADPlan.md) §0.)
- **Proofs are over abstract scalars** (agda-reals' ordered Heyting
  fields), never Agda floats. Emitted code is correct only up to
  floating-point effects, and every known deviation is listed in
  [PLAN.md §1.8](PLAN.md).
- **Demonstrations:** MLP and CNN inference and training on MNIST,
  checked against NumPy. The emitted code is single-threaded and
  competitive with single-threaded NumPy/OpenBLAS.

## Documentation

| Document | What it covers |
|---|---|
| [README.md](README.md) | Setup, make targets, layout (this file) |
| [docs/STYLE.md](docs/STYLE.md) | Agda style rules, resource limits, proof conventions, the pre-commit checklist |
| [docs/PERFORMANCE.md](docs/PERFORMANCE.md) | How to measure, how the pipeline and schedule work, how to add a schedule rule, current numbers |
| [docs/SIMPLIFY.md](docs/SIMPLIFY.md) | The simplifying dagger `_ᵀˢ`: every rewrite and fusion rule, what is deliberately not a rule, and how the proofs line up |
| [PLAN.md](PLAN.md) | Design (§1), milestones (§2), risks (§3), detailed work log and next steps (§4), status and module-by-module reference (§5) |
| [ADPlan.md](ADPlan.md) | The plan for automatic differentiation as CHAD-style functors (forward `D⃗`, reverse `D⃖`) over a linear fibre language: design, stages 0–6, results and log (§7). §0 gives the current state, the remaining steps (derivative theorems for the new `grad`, retiring the old reverse mode) and the parked items |
| [DesignRoadmap.md](DesignRoadmap.md) | Review of the architecture, open design questions, the literature notes and spikes behind ADPlan.md |
| [Factorization.md](Factorization.md) | Which parts of the project could be separate libraries |
| PLAN.md §1.8 | Every place where emitted code deviates from IEEE 754 or from what the proofs say. Must be kept current |

## Requirements

- Agda 2.7.0.1 (built with GHC 9.4.8), with standard-library 2.3 and
  agda-categories registered in `~/.agda/libraries`. The build copies
  those two entries into a project-local `build/libraries` and never
  modifies `~/.agda/libraries`.
- agda-reals, as the pinned submodule `lib/agda-reals`, fetched
  automatically (`git submodule update --init`).
- LLVM/MLIR 23.x (tested with Homebrew 23.1.7): `mlir-opt`,
  `mlir-translate`, `opt`, `llc` and `clang` from one release. Override
  the location with `make LLVM_BIN=…`. MLIR syntax is not stable
  across releases.
- Python 3 with NumPy (1.26 tested), for the oracles and the MNIST scripts.

## Make targets

| Target | What it does |
|---|---|
| `make check` | Type-check everything (`src/AgdaMLIR/Everything.agda`), heap capped at 4 GB |
| `make profile` | Type-check from scratch with per-module times (each must be under 60 s) |
| `make gen` | Build the code generator `build/agda-mlir-gen` (GHC backend) |
| `make hello poly raw` | Smoke tests: print `hello`, `10`, `10` |
| `make test-random [N=… SEED=…]` | Random well-typed programs: verify and agree with the oracle |
| `make test-linalg` | Tensor programs (`linalg.generic`) agree with the oracle; the schedule leaves window scatters alone |
| `make test-grad` | Reverse-mode gradients agree with finite differences and, emitted, with the oracle (`grad` is the emission of the transposed forward mode, `AD.Full.Lin.Emit`; the hand-written `AD.Full` reverse mode `Rᵒ` is no longer selectable, it was about 6–7% faster on training: ADPlan.md Stage 3b) |
| `make size-forward` | Op counts of forward-mode AD (`D f`) against the primal and the reverse mode, before and after fusion |
| `make test-forward` | Forward-mode derivatives agree with finite differences and, emitted, with the oracle |
| `make bench-forward` | Run time of `D f` against the primal on larger programs (matmul, MLP, softmax), for three compilations of the rules |
| `make test-io` | Effectful programs: stdout, stderr, files and exit code equal the reference handler's |
| `make test-rng` | Random-number generators, Feistel permutations and the data-dependent gather: bit-exact against the oracle and a NumPy replay, plus statistical checks |
| `make mnist` | MNIST inference (MLP, CNN) against NumPy. Downloads MNIST into `build/mnist/raw` on first run |
| `make mnist-train` | Train the MLP on MNIST with emitted code (training set in memory, shuffled every epoch), checked against a NumPy replay (needs `make mnist`) |
| `make mnist-train-cnn` | The same for the CNN |
| `make bench` | Emitted matmul against NumPy |
| `make clean` | Remove `build/` and `_build/` |

Before every commit the full checklist in
[docs/STYLE.md](docs/STYLE.md#before-committing) must pass.

## Layout

| Path | Contents |
|---|---|
| `src/Syntax/` | Types, signatures, the free cartesian category and its universal property, effectful programs |
| `src/Signature/` | The primitives: `Arith`, `Real` (float ops and integer bit ops), `Cmp`, `Linalg` (maps, reductions, windows, convolutions), `Iota`, `Raw`, `Defined` |
| `src/Semantics/` | The reference semantics, the float oracle (`Float`), lawful scalars (`Lawful`), I/O |
| `src/Codegen/` | SSA blocks, the `emit` functor, its correctness, and MLIR printing |
| `src/Linear/` | Shapes, sums, Lin R, index and affine maps, einsum and its adjoints |
| `src/AD/` | The default reverse mode `grad` is the emission of the transposed forward mode (`Lin/`, `Full/Lin/Emit`, `Select`; ADPlan.md), specified against `Model` and the `*/Semantics` modules and proved adjoint to the tangent map in `Full/Lin/EmitCorrect`. The earlier hand-written reverse mode (`Reverse`, `Body`, `Full`) stays as the reference until its derivative theorems are restated (ADPlan.md 3b.5). Correctness theorems (`*/Correct`: the reverse derivative is the transpose of the tangent map), and the proofs that the tangents are true derivatives (`*/Deriv`; generic linear lemmas in `Linear.Deriv`) |
| `src/NN/` | MLP, CNN, softmax, losses, training step, random numbers |
| `src/Surface/` | Surface syntax for tensor programs |
| `src/Testing/` | Test programs, oracles and generators used by the `make test-*` targets |
| `src/Driver/Main.agda` | The generator executable (the only module that isn't `--safe`) |
| `runtime/rt.c` | C runtime: I/O, CSV reader, `memrefCopy` |
| `runtime/linalg.transform.mlir` | The transform-dialect schedule (tiling, vectorisation) |
| `test/` | Test and MNIST scripts, NumPy oracles and replays, `cc.sh` (LLVM IR to executable) |
| `bench/` | Matmul benchmark |
| `lib/agda-reals/` | Submodule: constructive reals and abstract real structures |
