#!/bin/sh
# Phase 3: compile and validate standalone Agda-generated linalg.generic
# kernels with IREE (Apple Silicon Metal on macOS; CUDA/Vulkan/ROCm/CPU
# on Linux) against the Agda float oracle.
#
# Environment variables:
#   IREE_TARGET   IREE HAL target device (default: metal on Darwin, local on Linux)
#   IREE_DEVICE   iree-run-module --device (default: metal on Darwin, local-task on Linux)
#   REQUIRE_IREE  if set to 1, fail when iree-compile is absent
set -eu

GEN=build/agda-mlir-gen
OS=$(uname -s)

if [ "$OS" = "Darwin" ]; then
  IREE_TARGET="${IREE_TARGET:-metal}"
  IREE_DEVICE="${IREE_DEVICE:-metal}"
else
  IREE_TARGET="${IREE_TARGET:-local}"
  IREE_DEVICE="${IREE_DEVICE:-local-task}"
fi

if ! command -v iree-compile >/dev/null 2>&1 || ! command -v iree-run-module >/dev/null 2>&1; then
  echo "iree: iree-compile / iree-run-module not found on PATH."
  echo "      Install with: pip install iree-base-compiler iree-base-runtime"
  echo "      Then re-run:  make test-iree (default target on ${OS}: ${IREE_TARGET})"
  if [ "${REQUIRE_IREE:-0}" = "1" ]; then
    exit 1
  fi
  exit 0
fi

mkdir -p build
"$GEN" kernel | sed 's/ attributes { llvm\.emit_c_interface }//g' > build/iree_kernels.mlir
"$GEN" kernel-expected > build/iree_kernels.expected

EXTRA_FLAGS=""
CHECK_FLAGS="--demote-f64"
if [ "$IREE_TARGET" = "local" ]; then
  EXTRA_FLAGS="--iree-hal-local-target-device-backends=llvm-cpu"
elif [ "$IREE_TARGET" = "metal" ]; then
  EXTRA_FLAGS="--iree-metal-compile-to-metallib=false"
fi

iree-compile \
  "--iree-hal-target-device=${IREE_TARGET}" \
  $EXTRA_FLAGS \
  build/iree_kernels.mlir \
  -o build/iree_kernels.vmfb

"${PYTHON:-python3}" test/iree_check.py build/iree_kernels.vmfb build/iree_kernels.expected "$IREE_DEVICE" $CHECK_FLAGS
