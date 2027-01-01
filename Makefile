# agda-mlir build.
#
# LLVM_BIN must contain mlir-opt, mlir-translate and clang from ONE
# pinned LLVM release (MLIR syntax is not stable across releases).
# Pinned: LLVM 23.x (tested with Homebrew 23.1.7).
LLVM_BIN       ?= $(shell brew --prefix llvm 2>/dev/null)/bin
MLIR_OPT       := $(LLVM_BIN)/mlir-opt
MLIR_TRANSLATE := $(LLVM_BIN)/mlir-translate
CLANG          := $(LLVM_BIN)/clang

# Libraries: agda-reals and agda-nn are the submodules lib/agda-reals and
# lib/agda-nn (pinned), found through a project-local libraries file, not
# ~/.agda/libraries; the stdlib and agda-categories entries are copied
# from there.  agda-nn has a submodule for agda-reals too, which stays
# empty here: agda-reals is registered once (see `make pins`).
LIBS := $(CURDIR)/build/libraries
SUBLIBS := lib/agda-reals/agda-reals.agda-lib lib/agda-nn/agda-nn.agda-lib

PYTHON ?= $(if $(wildcard $(CURDIR)/.venv/bin/python),$(CURDIR)/.venv/bin/python,python3)
export PYTHON

# Type-checking must fit in 4GB of heap; each module should check in
# under a minute (see `make profile`).
AGDA := agda --library-file=$(LIBS) +RTS -M4G -RTS
# One Agda process per module: a single process checking the tree from
# cold keeps every module's memory and can exceed the cap.
CHECK := $(PYTHON) scripts/check-each.py
# The generated driver is capped too (baked into the executable).
GHC_FLAGS := --ghc-flag=-with-rtsopts=-M4G

BUILD := build
GEN   := $(BUILD)/agda-mlir-gen
SRCS  := $(shell find src lib/agda-nn/src -name '*.agda')

$(LIBS): $(HOME)/.agda/libraries $(SUBLIBS)
	@mkdir -p $(dir $@)
	@grep -E '(standard-library|agda-categories)\.agda-lib' $(HOME)/.agda/libraries > $@
	@printf '%s\n' $(addprefix $(CURDIR)/,$(SUBLIBS)) >> $@

# Not --recursive.
$(SUBLIBS):
	git submodule update --init $(@D)

# Lowering pipeline (M0/M1: scalars + func + llvm only).
PIPELINE := --convert-arith-to-llvm --convert-func-to-llvm --reconcile-unrealized-casts

# Tensor programs (M3, M7): fuse elementwise maps (one loop, no full-size
# intermediate), clean up, tile and vectorise the contractions
# (runtime/linalg.transform.mlir), bufferize, lower to loops and vectors,
# then to LLVM.  Executables are built by test/cc.sh (opt, llc with FMAs).
SCHEDULE := runtime/linalg.transform.mlir
PAR_SCHEDULE := runtime/linalg-par.transform.mlir
GPU_SCHEDULE := runtime/linalg-gpu.transform.mlir
FUSE_PIPELINE := --canonicalize --cse --linalg-fuse-elementwise-ops --canonicalize --cse
SCHEDULE_PIPELINE := --transform-preload-library=transform-library-paths=$(SCHEDULE) --transform-interpreter --canonicalize --cse
PAR_SCHEDULE_PIPELINE := --transform-preload-library=transform-library-paths=$(PAR_SCHEDULE) --transform-interpreter --canonicalize --cse
LINALG_PIPELINE := $(FUSE_PIPELINE) $(SCHEDULE_PIPELINE) \
  '--one-shot-bufferize=bufferize-function-boundaries allow-return-allocs-from-loops' --buffer-deallocation-pipeline \
  --convert-linalg-to-loops --convert-vector-to-scf=full-unroll=true --scf-forall-to-for --convert-scf-to-cf --expand-strided-metadata --lower-affine \
  --finalize-memref-to-llvm --convert-math-to-libm --convert-vector-to-llvm --convert-math-to-llvm --convert-arith-to-llvm \
  --convert-index-to-llvm --convert-func-to-llvm --convert-cf-to-llvm --convert-ub-to-llvm \
  --reconcile-unrealized-casts
LINALG_PAR_PIPELINE := $(FUSE_PIPELINE) $(PAR_SCHEDULE_PIPELINE) \
  '--one-shot-bufferize=bufferize-function-boundaries allow-return-allocs-from-loops' --buffer-deallocation-pipeline \
  --convert-linalg-to-loops --convert-vector-to-scf=full-unroll=true \
  --scf-forall-to-parallel --convert-scf-to-openmp --canonicalize --convert-scf-to-cf \
  --expand-strided-metadata --lower-affine \
  --finalize-memref-to-llvm --convert-math-to-libm --convert-vector-to-llvm --convert-math-to-llvm --convert-arith-to-llvm \
  --convert-index-to-llvm --convert-func-to-llvm --convert-cf-to-llvm --convert-openmp-to-llvm --convert-ub-to-llvm \
  --reconcile-unrealized-casts

.PHONY: docs-check test-harness check pins html htmlserve profile gen size-forward bench-forward test-forward hello poly raw test-random test-linalg test-io test-grad test-rng test-kernel test-scan test-par bench-par test-gpu test-iree mnist mnist-train mnist-train-adam mnist-train-cnn bench clean
.PRECIOUS: $(BUILD)/%.mlir $(BUILD)/%.ll

check: $(LIBS)
	$(CHECK) src/AgdaMLIR/Everything.agda src/AgdaMLIR/Models.agda -- $(AGDA)

# The submodules are checked out at their pins, and agda-nn was checked
# against the agda-reals pinned here.
pins:
	test/pins.sh

# The documents' links, module names and make targets, and the pins.
# Seconds, no Agda; .githooks/pre-commit runs it.
docs-check: pins
	$(PYTHON) -I test/docs_check.py

# Type-check with HTML output (build/html), then serve it locally.
# Reuses interfaces from `check` and skips HTML regeneration when no
# .agda source is newer than $(HTML_DIR)/.stamp.
HTML_DIR := $(BUILD)/html
html: check
	@if [ ! -f $(HTML_DIR)/.stamp ] || [ -n "$$(find src lib/agda-nn/src -name '*.agda' -newer $(HTML_DIR)/.stamp 2>/dev/null)" ]; then \
	  $(AGDA) --html --html-dir=$(HTML_DIR) src/AgdaMLIR/Everything.agda && \
	  $(AGDA) --html --html-dir=$(HTML_DIR) src/AgdaMLIR/Models.agda && \
	  touch $(HTML_DIR)/.stamp; \
	fi

htmlserve: html
	$(PYTHON) -m http.server 8888 --directory $(HTML_DIR)

# Per-module type-checking times, from scratch.
profile: $(LIBS)
	rm -rf _build
	$(CHECK) src/AgdaMLIR/Everything.agda src/AgdaMLIR/Models.agda -- $(AGDA)

$(GEN): $(SRCS) $(LIBS)
	@mkdir -p $(BUILD)
	$(CHECK) src/Driver/Main.agda -- $(AGDA)
	$(AGDA) --compile $(GHC_FLAGS) --compile-dir=$(BUILD)/MAlonzo src/Driver/Main.agda
	mv $(BUILD)/MAlonzo/Main $(GEN)

gen: $(GEN)

$(BUILD)/%.mlir: $(GEN)
	$(GEN) $* > $@

$(BUILD)/%.ll: $(BUILD)/%.mlir
	$(MLIR_OPT) $< $(PIPELINE) | $(MLIR_TRANSLATE) --mlir-to-llvmir -o $@

$(BUILD)/%.exe: $(BUILD)/%.ll runtime/rt.c
	$(CLANG) -Wno-override-module $^ -o $@ -lm

hello poly raw: %: $(BUILD)/%.exe
	./$<

# The comparisons of the test scripts reject what they should.
test-harness:
	test/close_test.sh
	$(PYTHON) -I test/docs_check_test.py

# M2 exit test: random programs verify and agree with the oracle.
N    ?= 200
SEED ?= 1
test-random: $(GEN)
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	PIPELINE="$(PIPELINE)" test/random.sh $(N) $(SEED)

# M3: tensor contractions as linalg.generic agree with the oracle.
test-linalg: $(GEN)
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	FUSE_PIPELINE="$(FUSE_PIPELINE)" SCHEDULE_PIPELINE="$(SCHEDULE_PIPELINE)" \
	LINALG_PIPELINE="$(LINALG_PIPELINE)" test/linalg.sh

# M6: reverse-mode gradients agree with finite differences (oracle, f64).
# The gradient programs, emitted to MLIR, agree with the oracle.
test-grad: $(GEN)
	@$(GEN) grad-check > $(BUILD)/grad.out; s=$$?; cat $(BUILD)/grad.out; exit $$s
	@grep -q '^ok' $(BUILD)/grad.out
	@! grep -q -e FAIL -e 'no reverse' $(BUILD)/grad.out
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	LINALG_PIPELINE="$(LINALG_PIPELINE)" test/grad.sh

# Code size of forward-mode AD against the primal and the reverse mode
# (Testing.Forward): ops per emitted function, before and after fusion.
size-forward: $(GEN)
	MLIR_OPT=$(MLIR_OPT) FUSE_PIPELINE="$(FUSE_PIPELINE)" test/forward-size.sh

# Run time of forward-mode derivatives D f against the primal, for three
# compilations of AD.Forward.Linalg's rules (Testing.ForwardBench).
bench-forward: $(GEN)
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) LINALG_PIPELINE="$(LINALG_PIPELINE)" test/forward-bench.sh

# Forward-mode derivatives D f (AD.Forward.Linalg): in the oracle they agree
# with central differences of the primal; emitted, with the oracle's D f.
test-forward: $(GEN)
	@$(GEN) forward-check > $(BUILD)/forward.out; s=$$?; cat $(BUILD)/forward.out; exit $$s
	@grep -q '^ok' $(BUILD)/forward.out
	@! grep -q FAIL $(BUILD)/forward.out
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	LINALG_PIPELINE="$(LINALG_PIPELINE)" test/forward.sh

# M4: an effectful program's stdout, stderr, files and exit code agree
# with the reference handler's world.
test-io: $(GEN)
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	LINALG_PIPELINE="$(LINALG_PIPELINE)" test/io.sh

# Pseudo-random numbers (NN.Random) and integer bit operations: the
# emitted code agrees with the oracle bit for bit (Box-Muller normals:
# within a tolerance, libm), and 10^5 samples per sampler agree with a
# NumPy replay and pass statistical smoke tests.  Feistel permutations
# and the data-dependent gather (Testing.Perm): bit for bit against the
# oracle, bijections equal to a NumPy replay, smoke statistics.
test-rng: $(GEN)
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	LINALG_PIPELINE="$(LINALG_PIPELINE)" test/rng.sh

# M5: MNIST inference.  Downloads MNIST into build/mnist/raw if absent,
# trains an MLP and a CNN in NumPy, runs the generated programs on the
# 10000 test images, and compares their logits with NumPy's.
mnist: $(GEN)
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	LINALG_PIPELINE="$(LINALG_PIPELINE)" test/mnist.sh

# M3 benchmark: emitted matmul (loops / vectorized) against NumPy.
# M6: train an MLP on MNIST with the generated program (needs `make mnist`).
mnist-train: $(GEN)
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	LINALG_PIPELINE="$(LINALG_PIPELINE)" test/mnist_train.sh

# The same MLP trained with AdamW (NN.Adam).
mnist-train-adam: $(GEN)
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	LINALG_PIPELINE="$(LINALG_PIPELINE)" test/mnist_train.sh adamw

# M6: train the CNN on MNIST with the generated program (needs `make mnist`).
mnist-train-cnn: $(GEN)
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	LINALG_PIPELINE="$(LINALG_PIPELINE)" test/mnist_train_cnn.sh

bench: $(GEN)
	LLVM_BIN=$(LLVM_BIN) test/bench.sh

# Phase 1: standalone C-ABI kernels called from Python ctypes (single-core and OpenMP).
test-kernel: $(GEN)
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	LINALG_PIPELINE="$(LINALG_PIPELINE)" LINALG_PAR_PIPELINE="$(LINALG_PAR_PIPELINE)" \
	test/kernel.sh

# End-to-end test for pure differentiable bounded `scan n` (scf.for + tape-based AD).
test-scan: $(GEN)
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	LINALG_PIPELINE="$(LINALG_PIPELINE)" \
	test/scan.sh

# Phase 1: run test-linalg and test-grad through the parallel OpenMP pipeline.
test-par: $(GEN)
	USE_OMP=1 MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	FUSE_PIPELINE="$(FUSE_PIPELINE)" SCHEDULE_PIPELINE="$(PAR_SCHEDULE_PIPELINE)" \
	LINALG_PIPELINE="$(LINALG_PAR_PIPELINE)" test/linalg.sh
	USE_OMP=1 MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	LINALG_PIPELINE="$(LINALG_PAR_PIPELINE)" test/grad.sh

# Phase 1: single-threaded vs. parallel OpenMP matmul benchmark via C-ABI ctypes.
bench-par: $(GEN)
	MLIR_OPT=$(MLIR_OPT) MLIR_TRANSLATE=$(MLIR_TRANSLATE) CLANG=$(CLANG) \
	LINALG_PIPELINE="$(LINALG_PIPELINE)" LINALG_PAR_PIPELINE="$(LINALG_PAR_PIPELINE)" \
	test/bench_par.sh

# Phase 3: upstream MLIR GPU lowering (NVVM PTX + ROCDL AMDGPU ISA).
test-gpu: $(GEN)
	MLIR_OPT=$(MLIR_OPT) GPU_SCHEDULE=$(GPU_SCHEDULE) test/gpu.sh

# Phase 3: IREE backend (Apple Silicon Metal on macOS; CUDA/Vulkan/ROCm/CPU on Linux).
test-iree: $(GEN)
	test/iree.sh

clean:
	rm -rf $(BUILD) _build
