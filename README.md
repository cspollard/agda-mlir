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
  the points where a max's entries cross. This includes the MNIST cross-entropy loss
  (`NN.Loss.Deriv`), and the gradient of the MLP's and the CNN's
  training loss (`NN.MLP.Deriv`, `NN.CNN.Deriv`; what they assume is in
  [docs/TRUST.md](docs/TRUST.md)).
  The gradient theorems are about `grad` as emitted
  (`Rᵉ`, the transposed forward mode; [ADPlan.md](ADPlan.md) §0).
- **Proofs are over abstract scalars** (agda-reals' ordered Heyting
  fields), never Agda floats. Emitted code is correct only up to
  floating-point effects, and every known deviation is listed in
  [PLAN.md §1.8](PLAN.md).
- **Universal approximation theorems** ([UAT.md](https://github.com/cspollard/agda-nn/blob/main/UAT.md)) are proved
  for the networks the compiler builds, in their reference semantics:
  MLPs and deep stacks (ReLU and the compiler's other activations;
  abstractly, every non-polynomial activation that is
  uniformly continuous on each interval, over a Cauchy-complete field,
  by a constructive proof of Leshno, Lin, Pinkus and Schocken's theorem), deep sets
  (`relu-deep-setsᵈ-nn`), message-passing networks on graphs with real
  features (`relu-mpnn-nn`, and the colour-refinement bound), and
  transformers, for equivariant targets and, with positional encodings,
  all targets (`transformer-equivariant-nn`, `transformer-pos-nn`). The
  approximation is uniform on boxes, with networks computed from the
  target's modulus of continuity.
- **Demonstrations:** MLP and CNN inference and training on MNIST,
  checked against NumPy (competitive with single-threaded NumPy/OpenBLAS),
  plus standalone C-ABI kernels callable from Python `ctypes`, multi-core
  OpenMP CPU lowering, upstream MLIR GPU lowering (NVVM PTX & ROCDL AMDGPU),
  and IREE backend integration ([ExpandPlan.md](ExpandPlan.md)).

## What a program looks like

A network is a composition of layers (`NN.Layer`), each carrying its
parameters and their initialiser; the forward passes are terms with
named variables (`Surface.Linalg`; float evidence `{fl = fl}` elided):
```agda
denseᵗ x p = map₂ id′ (fromⁱ π₂ⁱ) (λ a c → a + c) (matmul x (fst p)) (snd p)   -- NN.MLP
mlp b n h m = dense b n h ⊳ relu ▹ dense b h m
net         = conv ⊳ relu ⊳ pool ▹ dense                                -- NN.CNN
```
Training is one record for the loop combinator `NN.Loop`, which builds
the whole effectful program: initialise (He, from a seed) or read the
parameters, load the data once, shuffle each epoch, take one optimiser
step per batch with the gradient from `grad`, write the parameters
(`Testing.Train`):
```agda
task = record
  { net = mlp s fl b n h m ; prep = Loop.divideBy s fl _ 255 ; loss = crossEntropy s fl b m
  ; optimiser = SGD _ k d      -- or adam (adamWAt η λ) _  (NN.Adam)
  ; files = ("w1" , "b1") , ("w2" , "b2") ; initial = "init_" ; trained = ""
  ; dir = dir ; nb = nb ; epochs = epochs ; seed = seed ; shuffle = shuffle }
```
Inference is the same for `NN.Classify` (`Testing.MLP`, `Testing.CNN`).
Effectful programs are written in `do` notation with named results
(`Syntax.Prog.Term`, proven to compile to what it means), for example
the body of `NN.Classify.program`:
```agda
program = compileᴾ do
  x ← readFrom (path "" "x") (ι b ⊗ Zx) s
  p ← readAll (path params) (Par net) files
  y ← value (call (lin (model net)) (x , p))
  writeTo (path out "logits") y
  writeTo (path out "probs") (call (lin (softmaxPF s fl π₁ⁱ _)) (y , ⟨⟩))
  writeTo (path out "pred") (call (li (argmax s fl b m)) y)
  return (op (inj₁ (inj₁ (inj₁ (const i32 0)))) ⟨⟩)
```

## Documentation

| Document | What it covers |
|---|---|
| [README.md](README.md) | Setup, make targets, layout (this file) |
| [docs/TRUST.md](docs/TRUST.md) | What is proven, what the theorems assume, and what is trusted |
| [docs/STYLE.md](docs/STYLE.md) | Agda style rules, resource limits, proof conventions, the pre-commit checklist |
| [docs/PERFORMANCE.md](docs/PERFORMANCE.md) | How to measure, how the pipeline and schedule work, how to add a schedule rule, current numbers |
| [docs/SIMPLIFY.md](docs/SIMPLIFY.md) | The simplifying dagger `_ᵀˢ`: every rewrite and fusion rule, what is deliberately not a rule, and how the proofs line up |
| [PLAN.md](PLAN.md) | Design (§1), milestones (§2), risks (§3), detailed work log and next steps (§4, including the authoring-ergonomics plan and an assessment of the project's reach, "Reach and impact"), status and module-by-module reference (§5) |
| [ADPlan.md](ADPlan.md) | The plan for automatic differentiation as CHAD-style functors (forward `D⃗`, reverse `D⃖`) over a linear fibre language: design, stages 0–6, results and log (§7). §0 gives the current state (the restructure is finished, 2026-12-19) and the parked items with their triggers |
| [DesignRoadmap.md](DesignRoadmap.md) | Review of the architecture, open design questions, the literature notes and spikes behind ADPlan.md |
| [ExpandPlan.md](ExpandPlan.md) | Expansion roadmap for parallel CPU/GPU lowering, standalone C-ABI kernels, expanded `math.*` / structural / `scatterAdd` primitives, `parFor`, and scientific/statistical domains (Phases 1–3 complete) |
| [UAT.md](https://github.com/cspollard/agda-nn/blob/main/UAT.md) (in agda-nn) | Universal approximation theorems (MLPs, general activations, deep sets, graph networks, transformers): status and open items (§0), conventions, hierarchy, statements, phases as built and literature |
| [Factorization.md](Factorization.md) | Which parts of the project could be separate libraries |
| [UPSTREAM.md](https://github.com/cspollard/agda-nn/blob/main/UPSTREAM.md) (in agda-nn) | The ledger of lemmas staged for agda-reals (`Upstream.*`), proposals, and lemmas dropped because agda-reals has them |
| PLAN.md §1.8 | Every place where emitted code deviates from IEEE 754 or from what the proofs say. Must be kept current |

## Requirements

- Agda 2.7.0.1 (built with GHC 9.4.8), with standard-library 2.3 and
  agda-categories registered in `~/.agda/libraries`. The build copies
  those two entries into a project-local `build/libraries` and never
  modifies `~/.agda/libraries`.
- agda-reals and agda-nn, as the pinned submodules `lib/agda-reals` and
  `lib/agda-nn`, fetched automatically (`git submodule update --init`,
  not `--recursive`: agda-nn's own agda-reals is not used here).
- LLVM/MLIR 23.x (tested with Homebrew 23.1.7): `mlir-opt`,
  `mlir-translate`, `opt`, `llc` and `clang` from one release. Override
  the location with `make LLVM_BIN=…`. MLIR syntax is not stable
  across releases.
- Python 3 with NumPy (1.26 tested), for the oracles and the MNIST scripts.

## Reproducing the build

[Dockerfile](Dockerfile) holds the pinned toolchain (Agda, the
libraries and LLVM/MLIR 23) and builds the code generator. With the
submodules checked out:

```sh
git submodule update --init
docker build -t agda-mlir .
docker run --rm agda-mlir make test-grad
```

The first build compiles Agda and takes a while. CI
([test.yml](.github/workflows/test.yml)) builds this image and runs the
tests that need no data download on the emitted code. LLVM is pinned to
the 23 release series, not to a patch version.

## Make targets

| Target | What it does |
|---|---|
| `make check` | Type-check everything (`src/AgdaMLIR/Everything.agda`, then `Models.agda`), one Agda process per module ([scripts/check-each.py](scripts/check-each.py)), each capped at 4 GB of heap; modules unchanged since they last checked are skipped |
| `make pins` | The submodules are checked out at their pins, and agda-nn was checked against the agda-reals pinned here |
| `make docs-check` | Links, module names and `make` targets in the current documents, and `pins`; seconds, no Agda |
| `make profile` | Type-check from scratch with per-module times (each must be under 60 s) |
| `make gen` | Build the code generator `build/agda-mlir-gen` (GHC backend) |
| `make html`, `make htmlserve` | Type-check with HTML output in `build/html`; serve it on port 8888 |
| `make hello poly raw` | Smoke tests: print `hello`, `10`, `10` |
| `make test-harness` | The comparisons of the test scripts reject `NaN`, mismatched infinities and non-numbers, and `docs-check` rejects what it is there to find |
| `make test-random [N=… SEED=…]` | Random well-typed programs: verify and agree with the oracle |
| `make test-linalg` | Tensor programs (`linalg.generic`) agree with the oracle, including the activation functions of `Surface.Derived` at ±5 and ±100, and the set, graph, layer-norm, attention and transformer-block models; the schedule leaves window scatters alone |
| `make test-grad` | Reverse-mode gradients (including layer norm, attention and a transformer block) agree with finite differences and, emitted, with the oracle (`grad` is the emission of the transposed forward mode, `AD.Full.Lin.Emit`; the earlier hand-written reverse mode `Rᵒ` was deleted 2026-12-19; it was about 6–7% faster on training: ADPlan.md Stage 3b) |
| `make size-forward` | Op counts of forward-mode AD (`D f`) against the primal and the reverse mode, before and after fusion |
| `make test-forward` | Forward-mode derivatives agree with finite differences and, emitted, with the oracle |
| `make bench-forward` | Run time of `D f` against the primal on larger programs (matmul, MLP, softmax), for three compilations of the rules |
| `make test-io` | Effectful programs: stdout, stderr, files and exit code equal the reference handler's |
| `make test-rng` | Random-number generators, Feistel permutations and the data-dependent gather: bit-exact against the oracle and a NumPy replay, plus statistical checks |
| `make mnist` | MNIST inference (MLP, CNN) against NumPy. Downloads MNIST into `build/mnist/raw` on first run |
| `make mnist-train` | Train the MLP on MNIST with emitted code (training set in memory, shuffled every epoch), checked against a NumPy replay (needs `make mnist`) |
| `make mnist-train-adam` | The same MLP with AdamW (needs `make mnist`) |
| `make mnist-train-cnn` | The same for the CNN |
| `make bench` | Emitted matmul against NumPy |
| `make test-kernel` | Standalone C-ABI kernels (`llvm.emit_c_interface`) compiled as shared libraries and invoked from Python via `ctypes` (single-core and OpenMP) |
| `make test-par` | `test-linalg` and `test-grad` lowered through the parallel OpenMP pipeline (`runtime/linalg-par.transform.mlir`) |
| `make bench-par` | Single-threaded vs. parallel OpenMP matmul benchmark via standalone C-ABI `ctypes` |
| `make test-gpu` | Upstream MLIR GPU lowering (`runtime/linalg-gpu.transform.mlir`) verifying NVVM PTX and ROCDL AMDGPU ISA generation |
| `make test-iree` | Compile and validate standalone kernels with IREE (Apple Silicon Metal on macOS; CUDA/Vulkan/ROCm/CPU on Linux) |
| `make clean` | Remove `build/` and `_build/` |

Before every commit the full checklist in
[docs/STYLE.md](docs/STYLE.md#before-committing) must pass.

## Layout

| Path | Contents |
|---|---|
| `src/Syntax/` | Types, signatures, the free cartesian category and its universal property, named terms (`Term`), effectful programs (`Prog`) and their named front end (`Prog/Term`) |
| `src/Signature/` | The primitives: `Arith`, `Real` (float ops and integer bit ops), `Cmp`, `Linalg` (maps, reductions, windows, convolutions), `Iota`, `Raw`, `Defined` |
| `src/Semantics/` | The reference semantics, the float oracle (`Float`), lawful scalars (`Lawful`), I/O |
| `src/Codegen/` | SSA blocks, the `emit` functor, its correctness, and MLIR printing |
| `src/Linear/` | Shapes, sums, Lin R, index and affine maps, einsum and its adjoints |
| `src/AD/` | The default reverse mode `grad` is the emission of the transposed forward mode (`Lin/`, `Full/Lin/Emit`, `Select`; ADPlan.md), specified against `Model` and the `*/Semantics` modules and proved adjoint to the tangent map in `Full/Lin/EmitCorrect`. The proofs that the tangents are true derivatives and that `grad` computes the true gradient (`*/Deriv`, `Model/Deriv`; generic linear lemmas in `Linear.Deriv`); the forward-mode bundle functor (`Forward`). The earlier hand-written reverse mode was deleted on 2026-12-19 (ADPlan.md 3b.5) |
| `src/NN/` | Layers (`Layer`), MLP, CNN, deep sets (`Set`, `Aggregate`, `Stack`), message passing (`Graph`), attention and transformer blocks (`Attention`, `LayerNorm`, `Transformer`), softmax, argmax, losses, optimisers (`Train`), the training loop (`Loop`), inference (`Classify`), random numbers |
| `src/Surface/` | Surface syntax for tensor programs (`Linalg`, and `Full` over the whole signature) |
| `src/UAT/Link/` | Universal approximation for the compiled networks: the `NN` models (MLPs, deep stacks, sets, graphs, transformers) compute the abstract networks of agda-nn, so its theorems hold for them. The rest of `UAT.*` is in agda-nn |
| `src/Testing/` | Test programs, oracles and generators used by the `make test-*` targets |
| `src/Driver/Main.agda` | The generator executable (the only module that isn't `--safe`) |
| `runtime/rt.c` | C runtime: I/O, CSV reader, `memrefCopy` |
| `runtime/linalg.transform.mlir` | The transform-dialect schedule (tiling, vectorisation) |
| `test/` | Test and MNIST scripts, NumPy oracles and replays, `cc.sh` (LLVM IR to executable) |
| `bench/` | Matmul benchmark |
| `lib/agda-reals/` | Submodule: constructive reals and abstract real structures |
| `lib/agda-nn/` | Submodule: [agda-nn](https://github.com/cspollard/agda-nn), the abstract networks and the universal approximation theorems (`UAT.*` except `UAT.Link`), and lemmas staged for agda-reals (`Upstream.*`) |
