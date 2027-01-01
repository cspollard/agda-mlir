#!/bin/sh
# Phase 1 test: standalone C-ABI kernels (Testing.Kernel) compiled as
# shared libraries (no @main, no rt_* stdio calls) and invoked from
# Python via ctypes, checked against the Agda float oracle under both
# single-threaded (LINALG_PIPELINE) and OpenMP parallel
# (LINALG_PAR_PIPELINE) lowerings.
set -eu
B=build/kernel
mkdir -p build

EXT=so
case "$(uname -s)" in
  Darwin) EXT=dylib ;;
esac

build/agda-mlir-gen kernel          > "$B.mlir"
build/agda-mlir-gen kernel-expected > "$B.expected"

# Confirm the emitted module is a standalone kernel library: no @main, no @rt_.
if grep -q '@main' "$B.mlir" || grep -q '@rt_' "$B.mlir"; then
  echo "FAIL: standalone kernel module contains @main or @rt_* declarations"; exit 1
fi
if ! grep -q 'llvm.emit_c_interface' "$B.mlir"; then
  echo "FAIL: standalone kernel module missing llvm.emit_c_interface"; exit 1
fi

# 1. Single-threaded C-ABI library
eval "\"\$MLIR_OPT\" $B.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o "$B.ll"
test/cc_lib.sh "$B.ll" "$B.$EXT"
"${PYTHON:-python3}" test/kernel.py --test "$B.$EXT" "$B.expected"

# 2. Parallel OpenMP C-ABI library
eval "\"\$MLIR_OPT\" $B.mlir $LINALG_PAR_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o "$B.par.ll"
USE_OMP=1 test/cc_lib.sh "$B.par.ll" "$B.par.$EXT"
"${PYTHON:-python3}" test/kernel.py --test "$B.par.$EXT" "$B.expected"

# 3. Verify that parallel lowering actually emits OpenMP for a large kernel
#    (n=256 > chunk target 64) and gives exact results via ctypes.
build/agda-mlir-gen kernel-matmul 256 > "$B.mm256.mlir"
eval "\"\$MLIR_OPT\" $B.mm256.mlir $LINALG_PAR_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o "$B.mm256.par.ll"
OMP_CALLS=$(grep -c '__kmpc_fork_call' "$B.mm256.par.ll" || true)
if [ "$OMP_CALLS" -lt 1 ]; then
  echo "FAIL: parallel matmul 256 emitted 0 OpenMP __kmpc_fork_call regions"; exit 1
fi
USE_OMP=1 test/cc_lib.sh "$B.mm256.par.ll" "$B.mm256.par.$EXT"
"${PYTHON:-python3}" test/kernel.py --bench-matmul "$B.mm256.par.$EXT" 256 2
echo "ok: parallel matmul 256 emitted $OMP_CALLS OpenMP fork region(s) and passed exact check"

# 4. Phase 2 binary tensor I/O round-trip check
build/agda-mlir-gen kernel-binio > "$B.binio.mlir"
eval "\"\$MLIR_OPT\" $B.binio.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o "$B.binio.ll"
test/cc.sh "$B.binio.ll" "$B.binio.exe"
OUT=$("./$B.binio.exe")
WANT=$(printf '0,1,2\n3,4,5')
if [ "$OUT" != "$WANT" ]; then
  echo "FAIL: binary tensor I/O round-trip got '$OUT', want '$WANT'"; exit 1
fi
BYTES=$(wc -c < build/binio.bin | tr -d ' ')
if [ "$BYTES" -ne 24 ]; then
  echo "FAIL: build/binio.bin size $BYTES != 24 bytes (6 f32)"; exit 1
fi
echo "ok: binary tensor I/O round-trip (24 bytes) exact"

# 5. Phase 3 parFor (scf.forall) check under single-core and OpenMP
build/agda-mlir-gen kernel-parfor > "$B.parfor.mlir"
if ! grep -q 'scf\.forall' "$B.parfor.mlir"; then
  echo "FAIL: kernel-parfor missing scf.forall"; exit 1
fi
WANT_PF=$(printf '0,1,2\n1,2,3\n2,3,4\n3,4,5')
eval "\"\$MLIR_OPT\" $B.parfor.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o "$B.parfor.seq.ll"
test/cc.sh "$B.parfor.seq.ll" "$B.parfor.seq.exe"
OUT_SEQ=$("./$B.parfor.seq.exe")
if [ "$OUT_SEQ" != "$WANT_PF" ]; then
  echo "FAIL: parFor (single-core) got '$OUT_SEQ', want '$WANT_PF'"; exit 1
fi
eval "\"\$MLIR_OPT\" $B.parfor.mlir $LINALG_PAR_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o "$B.parfor.par.ll"
PF_OMP=$(grep -c '__kmpc_fork_call' "$B.parfor.par.ll" || true)
if [ "$PF_OMP" -lt 1 ]; then
  echo "FAIL: parFor (OpenMP) emitted 0 __kmpc_fork_call regions"; exit 1
fi
USE_OMP=1 test/cc.sh "$B.parfor.par.ll" "$B.parfor.par.exe"
OUT_PAR=$("./$B.parfor.par.exe")
if [ "$OUT_PAR" != "$WANT_PF" ]; then
  echo "FAIL: parFor (OpenMP) got '$OUT_PAR', want '$WANT_PF'"; exit 1
fi
echo "ok: parFor (scf.forall) exact under single-core and OpenMP ($PF_OMP fork region)"
