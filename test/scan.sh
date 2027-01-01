#!/bin/sh
# End-to-end test for pure differentiable bounded `scan n` (Testing.Scan):
# verifies emitted scf.for MLIR lowers through LINALG_PIPELINE to a shared
# C-ABI library and agrees with both the Agda Float oracle and central
# finite differences.
set -eu
B=build/scan
mkdir -p build

EXT=so
case "$(uname -s)" in
  Darwin) EXT=dylib ;;
esac

build/agda-mlir-gen scan          > "$B.mlir"
build/agda-mlir-gen scan-expected > "$B.expected"

for pat in 'scf\.for' 'iter_args' 'tensor\.insert_slice' 'tensor\.extract_slice' 'llvm\.emit_c_interface'; do
  if ! grep -q "$pat" "$B.mlir"; then
    echo "FAIL: scan MLIR missing $pat"; exit 1
  fi
done

eval "\"\$MLIR_OPT\" $B.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o "$B.ll"
test/cc_lib.sh "$B.ll" "$B.$EXT"
"${PYTHON:-python3}" test/scan.py "$B.$EXT" "$B.expected"
