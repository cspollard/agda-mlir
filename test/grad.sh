#!/bin/sh
# M6 test: reverse-mode gradient programs (AD.Full, Testing.Grad)
# emitted as MLIR must compile and run, and every gradient entry must
# agree with the oracle's (f64; relative tolerance for summation order
# and libm).
set -eu
B=build/grad
mkdir -p build
build/agda-mlir-gen grad          > $B.mlir
build/agda-mlir-gen grad-expected > $B.expected
eval "\"\$MLIR_OPT\" $B.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $B.ll
"$CLANG" -Wno-override-module $B.ll runtime/rt.c -o $B.exe
./$B.exe > $B.actual
K=$(grep -c 'func.func @g' $B.mlir)
paste -d ' ' $B.expected $B.actual | awk -v k="$K" '
  function abs(x) { return x < 0 ? -x : x }
  NF != 3 { fails++; printf "FAIL line %d: %s\n", NR, $0; next }
  {
    want = $2; got = $3
    if (abs(want - got) > 1e-9 * abs(want) + 1e-12) {
      fails++; printf "FAIL line %d: expected %s, got %s\n", NR, want, got
    }
  }
  END {
    if (fails) { printf "%d/%d gradient entries wrong\n", fails, NR; exit 1 }
    printf "ok: %d gradient entries of %d emitted gradient programs agree with the oracle\n", NR, k
  }'
