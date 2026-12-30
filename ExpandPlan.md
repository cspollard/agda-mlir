# ExpandPlan: Extending `agda-mlir` for Broad Scientific, ML, and Parallel/GPU Workloads

An audit and concrete expansion plan for upgrading `agda-mlir` to support a
wider range of MLIR primitives, parallel CPU execution, and GPU backends, so
that the library is practically useful across machine learning, data analysis,
statistical inference, and scientific forward models.

## 0. Core Architectural Insight

**A strong, flexible, extensible DSL is the key.** Lowering to new execution
backends is a downstream concern that can always be added incrementally as
needed.

`agda-mlir` already has the two properties that make this separation real
rather than aspirational:

1. **Open categorical syntax, functorial interpretations.** Programs are
   morphisms of a free cartesian category over an open sum of typed signatures
   (`Signature.Full`), and reference semantics, AD, rewrites, and code
   generation are all functors out of it. Adding a domain primitive is a local
   extension of a signature and its interpretations—not a rewrite of the
   compiler.
2. **Value-semantics `linalg.generic` as the compilation boundary.** Pure
   tensor programs emit `linalg.generic` over static `tensor<...>` types with
   explicit `parallel` vs. `reduction` iterator types and affine indexing maps.
   This is the canonical high-level IR consumed by MLIR's CPU-parallel
   (`scf.forall` / OpenMP / `async`), GPU (`gpu` → NVVM / ROCDL / SPIR-V), and
   IREE (Metal / CUDA / ROCm / Vulkan / CPU) pipelines.

Because of this boundary, **parallel and GPU execution belong primarily below
the verified Agda layer** (in MLIR lowering pipelines, transform-dialect
schedules, and target runtimes). The Agda core stays `--without-K --safe`,
proofs remain over abstract ordered Heyting fields (`Semantics.Lawful`), and
each new backend is just another lowering path or functor over the same
verified programs.

The corollary is equally important: **the highest-leverage investment is making
the DSL expressive enough** to write real ML, data-analysis, statistical
inference, and forward-model programs cleanly, with verified gradients and
clean kernel boundaries.

---

## 1. Feasibility Audit

### 1.1 Parallel & GPU Execution

**Verdict: Highly feasible without changing `Syntax.Free`, `Semantics.*`, or `AD.*`.**

| Target | Toolchain Status (LLVM 23.x) | Path & Notes |
|---|---|---|
| **Multi-core CPU** | Works today (`mlir-opt` has `--convert-scf-to-openmp`, `--async-parallel-for`, `scf.forall`; `libomp` and `libmlir_async_runtime` are shipped) | Tile outer `parallel` loops above a work threshold via `transform.structured.tile_using_forall`, then lower to OpenMP or `async`. |
| **Apple Silicon GPU (Metal) & Cross-Platform GPUs** | Upstream MLIR 23 has no Metal/MPS backend (`llc` has `nvptx64`, `amdgpu`, `spirv`) | **IREE** (`iree-compile`) consumes pre-bufferization `linalg.generic` on tensors directly and compiles to Metal, CUDA, ROCm, Vulkan, and multi-core CPU without maintaining hand-rolled GPU transform schedules. |
| **Linux NVIDIA / AMD GPUs (upstream MLIR)** | Supported by upstream MLIR 23 (`gpu`, `nvvm`, `rocdl`, `spirv`) | Map `scf.forall` to `gpu.block` / `gpu.thread` via transform dialect, then lower through `--gpu-lower-to-nvvm-pipeline` or ROCDL on a GPU host with CUDA/ROCm runtime libs. |

**Key prerequisites & caveats:**

1. **Host/device and kernel/I/O separation.** Today `Codegen.Prog` emits a
   single `@main` function with interleaved `func.call @rt_*` stdio calls.
   GPU offload and Python/C interop require emitting pure computational kernels
   as standalone `func.func` entry points (already supported by
   `Codegen.Emit.TopDecl.func`) with a C-callable interface
   (`llvm.emit_c_interface`), keeping host I/O separate.
2. **Window scatters (`scatterᵃ`).** `runtime/linalg.transform.mlir` currently
   leaves `scatterᵃ` (whose output map is non-injective, e.g. `d1 * 2 + d4`)
   unscheduled. Parallelizing it safely on CPU or GPU requires either keeping
   window axes sequential per output tile or lowering to atomic accumulation.
3. **Floating-point reduction order (`PLAN.md` §1.8).** Parallelizing
   `parallel` loops (batches, output tiles, independent MCMC chains, ensemble
   forward models) preserves reduction order bit-for-bit. Parallelizing
   `reduction` loops (split-K contractions, GPU warp reductions) reorders
   additions—valid, but must be opt-in and recorded in `PLAN.md` §1.8.
4. **Keep low-level GPU primitives out of Agda syntax.** Putting `gpu.launch`,
   thread IDs, or barriers into `Syntax.Free` would complicate reference
   semantics with concurrency/race reasoning while duplicating what MLIR
   lowering already provides. The one high-level parallel construct worth
   considering in Agda is a semantically pure **`parFor` / `vmap`** combinator
   (meaning identical to `for` / `map`—zero proof burden) that emits
   `scf.forall` for embarrassingly parallel outer loops (multi-chain MCMC,
   bootstraps, batched forward-model ensembles).

### 1.2 MLIR Primitives for Target Domains

Current coverage (`Arith`, `Real`, `Cmp`, `Linalg`, `Iota`, `Prog`, CHAD AD)
is already strong for dense neural networks (MLP, CNN, Deep Sets, GNN,
Transformer) and basic RNG/shuffling. Below are the main gaps for **ML, data
analysis, statistical inference, and forward models**, ordered by effort vs.
payoff:

| Effort | Primitive / Capability | Target-Domain Value | Architectural Fit |
|---|---|---|---|
| **Easy (High ROI)** | **Expanded `math.*` scalar ops**: `erf`, `lgamma`, `digamma`, `tanh`, `log1p`, `expm1`, `absf`, `powf`, `atan2`, `floor`/`ceil` | **Stats:** Normal CDF (`erf`), Gamma/Beta/Dirichlet/Poisson/Student-t log-densities (`lgamma`, whose derivative needs `digamma`). **ML:** GELU (`erf`), accurate softplus/ELU (`log1p`/`expm1`, resolving `PLAN.md` §1.8 caveats). **Forward models:** geometry/physics (`atan2`, `powf`, `absf`). | Local extension of `Signature.Real` (or a new `Signature.Math` summed into `Σ`): add constructor, `RealOps` field, `printReal` line (`math.*`), and scalar derivative in `AD.Body.Lin`. |
| **Easy (High ROI)** | **Additional reduction combiners (`Comb`)**: `minᶜ`, `prodᶜ` | **Data analysis & stats:** min/max aggregations, product likelihoods, direct min-pooling without double negation. | Extend `Comb` in `Signature.Linalg` (`minimumf`, `mulf`/`muli`). |
| **Easy–Mod (High ROI)** | **Data-dependent `scatterAdd`** | **Unblocks reverse-mode AD through `gather`.** Today `AD.Full.Lin.Eval` returns `nothing` on `lscatterIx`, preventing differentiation through embeddings, sparse GNN edge aggregation, and binned histograms. | Add `scatterAdd` to `Signature.Iota` (unsigned clamped index, sequential/atomic accumulate) and wire `lscatterIx` in `AD.Full.Lin.Eval`. |
| **Easy–Mod (High ROI)** | **C ABI & binary I/O** | Today `runtime/rt.c` only reads/writes CSV text. Real datasets, MCMC traces, and scientific fields need raw binary / `.npy` I/O and direct invocation of compiled kernels from Python/NumPy (`ctypes`/`cffi`). | Emit `func.func` with `llvm.emit_c_interface` in `Codegen.Emit` + small binary read/write helpers in `runtime/rt.c`. |
| **Moderate (High ROI)** | **Structural tensor ops**: `pad`, `slice`, `concat`, `reshape` | **Forward models:** PDE/stencil boundary conditions (`pad`), state-vector packing (`concat`/`slice`). **Data analysis & ML:** multi-head splits, windowing, feature concatenation. | New `Signature.Tensor` using `tensor.pad`, `tensor.extract_slice`, `tensor.concat`. Clean in CHAD because `pad ↔ slice` and `concat ↔ split` are linear adjoint pairs. |
| **Moderate (High ROI)** | **Differentiable bounded `scan` / `for` (pure)** | **Forward models & stats:** ODE/PDE time-stepping (RK4), HMC/leapfrog integrators, Kalman filters, RNNs. Today `AD` stops at the pure category and cannot differentiate through `Prog.for`. | A pure bounded `scan n` storing its static-length trajectory tape (`ι n ⊗ S`) fits static `Prod` shapes and CHAD cleanly. |
| **Moderate** | **Dense linear-algebra solvers**: Cholesky (`cholesky`), triangular solve (`trsm`) | **Stats & forward models:** Multivariate Normal log-density, Gaussian Processes, Kalman filters, implicit PDE steps. | Either implement via bounded `for` loops (verified semantics automatically) or expose opaque primitives backed by LAPACK/runtime calls with analytical VJPs. |
| **Hard (Defer)** | **Dynamic shapes (`tensor<?xf32>`)** and **`sparse_tensor` dialect** | Variable-length sequences, arbitrary-size datasets, sparse FEM matrices. | Static `Prod` shapes are woven through `Linear.*`, `Semantics.Reference`, `AD.*`, and `linalg.transform.mlir`. Defer; use static-shape specialization and `gather`/`scatterAdd` COO edge lists for now. |

---

## 2. Concrete Phased Roadmap

All work follows `docs/STYLE.md` (`--without-K --safe`, no `with`/`rewrite`/instances/postulates, < 4 GB heap, < 60 s per module) and records any new floating-point deviations in `PLAN.md` §1.8.

### Phase 1 — Kernel/Library Emission & Multi-Core CPU Parallelism *(Done 2026-12-30)*
*Goal: Unlock standalone callable kernels and multi-core execution with zero changes to the verified Agda core.*

1. **Standalone kernel emission & C ABI** (`Codegen.Emit`, `Testing.Kernel`, `Driver.Main`):
   - Added `kernel` and `kernelCode` to `Codegen.Emit.TopDecl` emitting `func.func ... attributes { llvm.emit_c_interface }` with no `@main` and no `rt_*` stdio dependencies.
   - Added a zero-dependency Python `ctypes` harness (`test/kernel.py`, `test/cc_lib.sh`, `test/kernel.sh`, `make test-kernel`) supporting single- and multi-output tensor kernels (including `grad` outputs), validated against the Agda float oracle.
2. **Parallel CPU lowering pipeline** (`Makefile`, `runtime/linalg-par.transform.mlir`, `test/bench_par.sh`):
   - Added `LINALG_PAR_PIPELINE` tiling outer `parallel` loops into static chunks via `multitile_sizes` + `split` + `transform.structured.tile_using_forall` (target chunk 64 for matmul/dense, 16 for conv batch; small ops ≤ 64 fold away to 0 OpenMP calls), lowered via `--scf-forall-to-parallel --convert-scf-to-openmp --canonicalize` and linked with `-lomp`.
   - Verified with `make test-kernel` (4 C-ABI kernels + 256×256 OpenMP matmul) and `make test-par` (all 2184 `test-linalg` elements, 24 untouched window scatters, and all 748 `test-grad` entries agree with the oracle).
   - Measured on Apple M2 (`make bench-par`, standalone C-ABI `f32` matmul): `n=64` 15.3 → 33.8 GF/s (`omp=0`), `n=128` 16.6 → 48.5 GF/s (2.9×), `n=256` 16.9 → 90.7 GF/s (5.4×), `n=512` 17.8 → 167.8 GF/s (9.4×), `n=1024` 20.2 → 151.7 GF/s (7.5×), all exact.

### Phase 2 — High-Leverage DSL Primitives (ML, Stats, Data Analysis, Forward Models) *(Done 2026-12-30)*
*Goal: Make the DSL expressive enough for real statistical models, scientific simulations, and modern ML architectures, with end-to-end AD.*

1. **Scalar `math.*` expansion** (`Signature.Real`, `Signature.DecEq`, `Semantics.Float`, `AD.Body.*`, `Surface.Body`, `Surface.Derived`, `Makefile`):
   - Added 9 native MLIR `math.*` ops (`tanh`, `log1p`, `expm1`, `absf`, `erf`, `floor`, `ceil`, `powf`, `atan2`), lowered via `--convert-math-to-libm --convert-math-to-llvm`, with full forward/reverse AD rules (using exact `2 / √(4 · atan2(1, 1))` for `erf`'s derivative) and pure `--safe` oracle implementations (including ~1e-16 `erf`, `log1p`, `expm1`).
   - Added `gelu`, `softplusAccurate`, and `eluAccurate` to `Surface.Derived` while keeping existing UAT-linked activations intact. (`lgamma`/`digamma` have no native MLIR `math` dialect op and are deferred to runtime-backed or polynomial ops.)
2. **Reduction combiners & `scatterAdd`** (`Signature.Iota`, `AD.Full.*`, `Surface.Tensor`):
   - Added derived `min[_]` reduction (`-max(-x)`) in `Surface.Tensor` (inheriting verified AD, fusion, and derivative theorems).
   - Added data-dependent `scatterAdd` to `Signature.Iota` (clamped unsigned index, pure `linalg.generic` masked reduction over `Y`, parallelizable on CPU and GPU) and wired `lscatterIx` in `AD.Full.Lin.Eval` / `EvalSem`, unblocking reverse-mode AD through `gather` (embeddings, GNNs, histograms).
3. **Structural tensor ops** (`Signature.Iota`, `AD.Full.*`):
   - Added `slice`, `pad`, `concat`, and `reshape` (`tensor.extract_slice`, `tensor.pad`, `tensor.concat`, `tensor.reshape`) with proved linear adjoints (`slice ↔ pad`, `concat ↔ lsplit`, `reshape S T ↔ reshape T S`) in `AD.Full.Lin.Adjoint`, `Correct`, `Eval`, `EvalSem`, `Theory`, and `Deriv`.
4. **Binary tensor I/O** (`runtime/rt.c`, `Syntax.Prog`, `Semantics.Prog`, `Codegen.Prog`):
   - Added `writeBinT` / `readBinT` commands and `rt_fwrite_bin_*` / `rt_fread_bin_*` runtime helpers for exact host-endian raw binary tensor I/O.
   - Verified end-to-end in `make test-kernel` (8 C-ABI kernels / 104 elements under single-core and OpenMP, plus 24-byte binary I/O round-trip) and `make test-par`.

### Phase 3 — GPU Backend Lowering *(Done 2026-12-30)*
*Goal: Run the exact same verified pure kernels on GPUs without touching Agda proofs.*

1. **IREE backend (primary, cross-platform including Apple Silicon Metal)** (`test/iree.sh`, `test/iree_check.py`, `make test-iree`):
   - Strips `llvm.emit_c_interface` from the clean pre-bufferization `linalg.generic` kernel module and compiles via `iree-compile` (`--iree-hal-target-device=metal --iree-metal-compile-to-metallib=false` on macOS for JIT MSL compilation without full Xcode; `cuda` / `vulkan` / `hip` / `local` on Linux), validating all 8 kernels (104 elements) via `iree-run-module` against the Agda float oracle with zero Python package dependencies.
   - Verified live on **Apple Silicon Metal GPU** and **IREE `local-task` CPU** (IREE 3.15.0): all 8 kernels (104 elements, including `grad_matmul_f64`, `grad_math_f64`, `grad_gather_f64`, `grad_struct_f64`) agree with the oracle (`max_err=0` on matmul/dense/grad_matmul/grad_gather/grad_struct; `≤1.53e-5` on `f64→f32`-demoted transcendental `math_ops_f64`).
2. **Upstream MLIR GPU pipeline** (`runtime/linalg-gpu.transform.mlir`, `test/gpu.sh`, `make test-gpu`):
   - Added a two-stage transform schedule (`@gpu_tile` pre-bufferization + `@gpu_map` post-bufferization) tiling 3D and 5D contractions (excluding window scatters via `"agda.out"`) into 16×16 GPU thread blocks (`#gpu.block<y/x>`, `#gpu.thread<y/x>`), preserving exact reduction order.
   - Verified end-to-end ISA generation under LLVM 23.1.8 for both **NVIDIA NVVM PTX** (`--gpu-lower-to-nvvm-pipeline=cubin-format=isa`, `.maxntid 16, 16, 1`) and **AMD ROCDL AMDGPU `gfx90a`** (`--gpu-lower-to-rocdl-pipeline=binary-format=isa chip=gfx90a`): 5 `gpu.binary` modules across `kernel` (including both contractions of `grad_matmul_f64` and `grad_gather_f64`), 1 for `matmul 256`, and 64 across `test-linalg`.
3. **Pure parallel `parFor` combinator in Agda** (`Syntax.Prog`, `Semantics.Prog`, `Codegen.Prog`, `Syntax.Prog.Term`, `Syntax.Prog.Term.Sound`):
   - Added `parFor : (n : ℕ) (S : Prod) (s : Scalar) → (Γ × Index) ⇒ ‵ tensor S s → Prog H (Γ × ‵ tensor (ι n ⊗ S) s) B → Prog H Γ B` (and named-variable `parFor` in `Syntax.Prog.Term`), proved functorial (`pre-sem`, `seq-sem`, `keep-sem`) and sound (`compile-soundᴾ` via finite `Vec.tabulate` without funext).
   - Emits value-semantics `scf.forall` + `tensor.parallel_insert_slice`, lowering sequentially via `--scf-forall-to-for` (`LINALG_PIPELINE`), to OpenMP via `--scf-forall-to-parallel --convert-scf-to-openmp` (`LINALG_PAR_PIPELINE`), and to GPU blocks via `@gpu_map`.
   - Verified end-to-end in `make test-kernel` (`kernel-parfor` produces exact results under single-core and OpenMP with 2 fork regions).

### Phase 4 — Differentiable Loops & Domain Libraries
*Goal: Demonstrate and stress-test the upgraded DSL on non-MLP/CNN workloads.*

1. **Differentiable bounded `scan` / `for`:**
   - Add a pure bounded `scan n` primitive with tape-based reverse-mode AD (and forward-mode tangent propagation), proved sound over abstract reals.
2. **Dense linear algebra (`cholesky`, `trsm`):**
   - Implement via bounded `scan`/`for` or as runtime-backed primitives with analytical VJPs.
3. **Domain showcase modules** (alongside `src/NN/`):
   - **`Stats`**: Normal / Gamma / Dirichlet / Multivariate Normal log-densities, Cholesky, and an HMC/leapfrog sampler with verified gradients.
   - **`Sim` / `Forward`**: An ODE integrator (RK4) and a 2D PDE stencil forward model (using `pad` + `scan`) with adjoint sensitivities, checked against NumPy/SciPy.

---

## 3. Non-Goals (For Now)

- **Dynamic shapes (`tensor<?xf32>`)**: High proof and schedule cost across the entire codebase; defer until static-shape specialization is a proven blocker.
- **First-class `sparse_tensor` dialect**: Breaks the Naperian container model (`P S → R`); use dense tensors + `gather`/`scatterAdd` COO index lists instead.
- **Low-level GPU dialect (`gpu.launch`, shared memory, barriers) in Agda syntax**: Belongs in MLIR lowering/schedules, not the verified source DSL.
