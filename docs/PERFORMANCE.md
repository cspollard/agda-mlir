# Performance guidelines

How the emitted code is made fast, how to measure it, and the rules
that keep speed-ups from changing results silently. The detailed log
of each change, with its measurements, is in PLAN.md §4
("Performance (M7, single core)" and "Matmul benchmark").

## Principles

1. **Correctness first, then speed, inside the verified layer where
   possible.** Rewrites at the categorical level (fusion `fuse`/`mfuse`,
   CSE, fusion of derivative code `fuseˢ`, symbolic zeros in AD) are proven. Rewrites below it (the MLIR
   pipeline, the transform schedule, LLVM) are not, so they are kept
   simple and tested against the oracle.
2. **Do not reorder floating-point reductions silently.** Tiling and
   vectorisation keep each reduction in its original order and
   accumulate in a register tile. If a change does reorder (a split
   reduction, per-thread partial sums, reassociation), add an entry to
   PLAN.md §1.8 in the same change. Fused multiply-adds
   (`-fp-contract=fast`) are already listed there.
3. **No fast-math flags in emitted MLIR.** MLIR's folding then respects
   IEEE. It does not fold `x + 0.0`; the AD avoids emitting such terms
   with symbolic zeros instead.
4. **Single-threaded unless it pays.** At MNIST sizes, threads lose:
   NumPy's threaded run is about 10× slower than its single-threaded
   one. Multithreading is planned only above a size threshold, and only
   over parallel loops (PLAN.md §4, next steps).
5. **Every speed-up is measured on the real workload** (MNIST training
   or inference), and on a standalone case when it targets one op.

## Measuring

- Time the executable alone, single-threaded, as the median of at
  least 3 runs (5 for small differences). Report the spread. Background
  load easily moves short runs (0.15 s vs 0.25 s) by 50%.
- Report peak memory alongside time. The MNIST scripts print both, and
  for anything else use `/usr/bin/time -l` on macOS.
- To find where time goes, run `sample <pid>` on the running
  executable. The generated code is mostly inlined into `main`, so
  use a leaf-frame histogram and the disassembly to tell loops apart.
- Split data input from compute by stubbing the reader, or with timing
  probes (`rt_tick` in a scratch copy of the MLIR).
- Compare with NumPy on the same loop (data preloaded, OpenBLAS,
  `OPENBLAS_NUM_THREADS=1` for single-thread figures).
- Record the before and after numbers, the machine, and the method in
  PLAN.md.

## The pipeline

Executables are built in three stages:

1. `LINALG_PIPELINE` in the Makefile, with `mlir-opt`:
   - canonicalize and CSE; fuse elementwise ops
     (`--linalg-fuse-elementwise-ops`); canonicalize and CSE;
   - the transform schedule (`runtime/linalg.transform.mlir`, run by
     `--transform-interpreter`); canonicalize and CSE;
   - one-shot bufferization and buffer deallocation; lower to loops and
     vectors (`convert-vector-to-scf=full-unroll`), then to LLVM.
2. `mlir-translate --mlir-to-llvmir`.
3. `test/cc.sh`: `opt -O3`, then `llc -O3 -mcpu=native -fp-contract=fast`,
   then link with `runtime/rt.c`.
   - `clang` ignores `-ffp-contract=fast` for IR input, hence `llc`.
   - `-mcpu=native` makes executables host-specific.

The pass order matters. The schedule needs canonicalized, fused IR,
and `hoist_loop_invariant_subsets` must run after the vector patterns.

## The transform schedule

`runtime/linalg.transform.mlir` tiles and vectorises the contractions.
Maps, elementwise ops, reductions and fills are left to LLVM's loop
vectoriser.

**How ops are matched.**
- First, every `linalg.generic` gets an `agda.out` attribute holding its
  output affine map (`transform.annotate`).
- Each rule then matches by `iterator_types` and the exact `agda.out`
  map.
- Matching the output map exactly keeps the rules off `scatterᵃ` (the
  window cotangent, whose output map has window terms like
  `d1 * 2 + d4`). In this LLVM, `transform.match.structured.init`
  ignores its permutation attributes, which is why the annotation is
  used.
- Ops are never matched by name: elementwise fusion and the AD produce
  generics, not named ops.

**The current rules:**

| Loops | Op | What the rule does |
|---|---|---|
| (p, p, r) and its AD transposes | matmul | Interchange to (m, n, k); register tiles of about 4×16 from `multitile_sizes`; vectorise; hoist accumulators over k |
| (p, p, r, r, r) | dense layer on a 4-d input | 4×16 tiles; the three reductions stay sequential in order |
| (p, p, p, p, r, r, r) | convolution | Specialise to `linalg.conv_2d_nhwc_hwcf`; tile; decompose to 1-d; input channels in chunks of 8 |
| (r, r, r, p, p, p, p), out `(d4, d5, d6, d3)` | convolution weight gradient | Interchange; tile 8×3×3×1; fold unit dims; vectorise |

**Rules for writing rules:**
- Use static shapes only. `multitile_sizes` plus `split` give two
  static tile sizes for any extent; never produce dynamic shapes.
- Keep the summation order (principle 2).
- Put each rule's steps in a named sequence with `failures(propagate)`,
  so it stops at its first failure. The sequence is called under
  `failures(suppress)`, so an op that can't be scheduled stays a plain,
  correct linalg op.
- `tile_using_for` needs the number of loop results written out, so
  sequences are per rank.
- Tile sizes that don't divide the extents cost `memrefCopy`s of the
  accumulator tiles (`runtime/rt.c` defines `memrefCopy` with the MLIR
  runtime's ABI).

**Adding a rule** (for a new layout or a new hot loop):
1. Find the op in the fused IR (`build/<prog>.mlir` through
   `FUSE_PIPELINE`) and note its iterator types and its output map.
2. Write the matcher (iterators plus exact `agda.out`) and the
   sequence. Check on a standalone case that the generated code is
   vectorised and the summation order is unchanged.
3. Add a case to `src/Testing/Linalg.agda` with this loop pattern and
   odd extents (primes, extents not divisible by the tile), checked
   against the oracle at all scalar types.
4. `make test-linalg` must still show every window scatter untouched
   before and after the schedule.
5. Measure the target workload (see Measuring) and record it in
   PLAN.md.

A contraction in a layout no rule lists stays as scalar loops. That
is correct, just slow. Coverage checking is a next step (PLAN.md §4,
item 6).

## Runtime and data

- `runtime/rt.c` reads CSV through a 256 KB buffer per handle, with an
  exact fast path: results equal `strtof`/`strtod` bit for bit. Any
  change to the reader must keep that, checked against `strtof`/`strtod`
  on edge cases.
- Training reads the CSV training set once into memory (about 190 MB
  at f32 for 60000 × 784) and gathers each batch from it by the
  epoch's permutation (`gather`, PLAN.md §4 "Pseudo-random numbers").
  Before, it reread the CSV every epoch (about 1 s of the MLP's 2.9 s)
  in 8 MB. The gather's inner loop is not vectorised (the index load
  stays in the loop: LLVM cannot tell the output from the index
  buffer); a C model of it puts the cost at about 0.05 s of 2.1 s.

## Current numbers

Measured 2026-12-22 on an Apple M2 Pro, single thread, LLVM 23.1.7, with
other work running on the machine (load average 9 to 17 on 10 cores), so
read differences of a few percent as noise. Times are repeated runs of
the built executable. The first launch of a freshly built binary is
slower, and that first launch is what the `make` targets print
(about 0.3 s for either inference run).

| Run | Time | Peak memory | Accuracy |
|---|---|---|---|
| `make mnist`, MLP inference (10000 images) | 0.13 s | 38 MB | 96.84% |
| `make mnist`, CNN inference | 0.17 s | 291 MB | 96.88% |
| `make mnist-train`, MLP, 5 epochs | 2.4 s | 192 MB | 97.51% |
| `make mnist-train-adam`, the same MLP with AdamW | 3.3 s | 200 MB | 97.49% |
| `make mnist-train-cnn`, CNN, 5 epochs | 9.2 s | 209 MB | 97.62% |

The times predate the sharing of ties (2026-12-22, [PLAN.md](../PLAN.md)
§1.8), which adds a count over each max reduction to the gradient; the
accuracies and memory are current.  Runs after the change took 2.8 s
(MLP), 3.6 s (AdamW) and 10.9 to 12.3 s (CNN) at a load average of
about 18, so they do not say what the change costs.  `make
bench-forward`'s row max has not been run since either.

The hand-written reverse mode `Rᵒ`, deleted 2026-12-19, trained the MLP in
2.1 s and the CNN in 8.1 s (measured 2026-12-13).

Forward-mode derivatives (`make bench-forward`, the shipped rules, variant
C), ms per call against the primal: elementwise 2.89 / 1.31 (2.21×), matmul
10.64 / 3.31 (3.22×), row max 0.46 / 0.15 (3.01×), softmax 1.98 / 1.14
(1.74×), MLP logits 16.73 / 5.09 (3.29×). These ratios are higher than on
2026-12-19 (1.6× to 2.7×) although every time is lower: the primals sped up
more than the derivatives (PLAN.md §4). All three variants, as measured
then, are in ADPlan.md §7, "Closing Stage 2".

For comparison (measured 2026-12-13, not repeated since), NumPy (OpenBLAS)
runs the MLP training loop in 1.5 s of
compute on one thread and 16 s with its default threads. The CNN's
291 MB is mostly the 216 MB convolution output for 10000 images; the
training runs' memory is the training set, kept in memory (shuffled
batches need random access).

Where CNN training time goes and what comes next is in PLAN.md §4
("Next, in order").
