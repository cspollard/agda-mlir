#!/bin/sh
# Phase 1 benchmark: standalone C-ABI f32 matmul (Testing.Kernel.benchMatmul)
# under single-threaded (LINALG_PIPELINE) vs. parallel OpenMP
# (LINALG_PAR_PIPELINE) lowerings, invoked from Python via ctypes.
set -eu
SIZES=${SIZES:-64 128 256 512 1024}
EXT=so
case "$(uname -s)" in
  Darwin) EXT=dylib ;;
esac
mkdir -p build

echo "=== Standalone C-ABI matmul: single-threaded vs. parallel OpenMP ==="
for n in $SIZES; do
  reps=$("${PYTHON:-python3}" -c "print(max(3, int(4e8 / (2 * $n ** 3))))")
  B="build/bench-par-$n"
  build/agda-mlir-gen kernel-matmul "$n" > "$B.mlir"
  eval "\"\$MLIR_OPT\" $B.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o "$B.seq.ll"
  test/cc_lib.sh "$B.seq.ll" "$B.seq.$EXT"
  eval "\"\$MLIR_OPT\" $B.mlir $LINALG_PAR_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o "$B.par.ll"
  USE_OMP=1 test/cc_lib.sh "$B.par.ll" "$B.par.$EXT"
  OMP_CALLS=$(grep -c '__kmpc_fork_call' "$B.par.ll" || true)
  printf "  [seq] "; "${PYTHON:-python3}" test/kernel.py --bench-matmul "$B.seq.$EXT" "$n" "$reps"
  printf "  [par, omp=%s] " "$OMP_CALLS"; "${PYTHON:-python3}" test/kernel.py --bench-matmul "$B.par.$EXT" "$n" "$reps"
done
