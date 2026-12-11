# agda-mlir build.
#
# LLVM_BIN must contain mlir-opt, mlir-translate and clang from ONE
# pinned LLVM release (MLIR syntax is not stable across releases).
# Pinned: LLVM 23.x (tested with Homebrew 23.1.7).
LLVM_BIN       ?= $(shell brew --prefix llvm 2>/dev/null)/bin
MLIR_OPT       := $(LLVM_BIN)/mlir-opt
MLIR_TRANSLATE := $(LLVM_BIN)/mlir-translate
CLANG          := $(LLVM_BIN)/clang

# Type-checking must fit in 4GB of heap; each module should check in
# under a minute (see `make profile`).
AGDA := agda +RTS -M4G -RTS

BUILD := build
GEN   := $(BUILD)/agda-mlir-gen
SRCS  := $(shell find src -name '*.agda')

# Lowering pipeline (M0/M1: scalars + func + llvm only).
PIPELINE := --convert-arith-to-llvm --convert-func-to-llvm --reconcile-unrealized-casts

.PHONY: check profile gen hello poly raw clean
.PRECIOUS: $(BUILD)/%.mlir $(BUILD)/%.ll

check:
	$(AGDA) src/Everything.agda

# Per-module type-checking times, from scratch.
profile:
	rm -rf _build
	$(AGDA) --profile=modules src/Everything.agda

$(GEN): $(SRCS)
	@mkdir -p $(BUILD)
	$(AGDA) --compile --compile-dir=$(BUILD)/MAlonzo src/Driver/Main.agda
	mv $(BUILD)/MAlonzo/Main $(GEN)

gen: $(GEN)

$(BUILD)/%.mlir: $(GEN)
	$(GEN) $* > $@

$(BUILD)/%.ll: $(BUILD)/%.mlir
	$(MLIR_OPT) $< $(PIPELINE) | $(MLIR_TRANSLATE) --mlir-to-llvmir -o $@

$(BUILD)/%.exe: $(BUILD)/%.ll runtime/rt.c
	$(CLANG) -Wno-override-module $^ -o $@

hello poly raw: %: $(BUILD)/%.exe
	./$<

clean:
	rm -rf $(BUILD) _build
