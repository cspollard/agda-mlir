#!/bin/sh
# M6 test: reverse-mode gradient programs (grad, Testing.Grad)
# emitted as MLIR must compile and run, and every gradient entry must
# agree with the oracle's (f64; relative tolerance for summation order
# and libm).
set -eu
B=build/grad
mkdir -p build
build/agda-mlir-gen grad          > $B.mlir
build/agda-mlir-gen grad-expected > $B.expected
eval "\"\$MLIR_OPT\" $B.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $B.ll
test/cc.sh $B.ll $B.exe
./$B.exe > $B.actual
K=$(grep -c 'func.func @g' $B.mlir)
paste -d ' ' $B.expected $B.actual | awk -v k="$K" "$(cat test/close.awk)"'
  NF != 3 { fails++; printf "FAIL line %d: %s\n", NR, $0; next }
  {
    want = $2; got = $3
    if (differ(want, got, 1e-9 * abs(want) + 1e-12)) {
      fails++; printf "FAIL line %d: expected %s, got %s\n", NR, want, got
    }
  }
  END {
    if (!NR) { print "FAIL: nothing to compare"; exit 1 }
    if (fails) { printf "%d/%d gradient entries wrong\n", fails, NR; exit 1 }
    printf "ok: %d gradient entries of %d emitted gradient programs agree with the oracle\n", NR, k
  }'
