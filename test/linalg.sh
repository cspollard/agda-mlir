#!/bin/sh
# M3 test: tensor contractions (Signature.Linalg) emitted as
# linalg.generic must bufferize, lower to loops and run, and every
# output element must agree with the oracle.  Inputs are small integers;
# integers are compared exactly, floats to a relative tolerance.
set -eu
B=build/linalg
mkdir -p build
build/agda-mlir-gen linalg          > $B.mlir
build/agda-mlir-gen linalg-expected > $B.expected
eval "\"\$MLIR_OPT\" $B.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $B.ll
"$CLANG" -Wno-override-module $B.ll runtime/rt.c -o $B.exe
./$B.exe > $B.actual
K=$(grep -c 'linalg.generic' $B.mlir)
paste -d ' ' $B.expected $B.actual | awk -v k="$K" '
  function abs(x) { return x < 0 ? -x : x }
  NF != 3 { fails++; printf "FAIL line %d: %s\n", NR, $0; next }
  {
    ty = $1; want = $2; got = $3; bad = 0
    if (ty == "f32" || ty == "f64") {
      # relative tolerance (exp, division and f32 rounding)
      tol = (ty == "f32") ? 1e-5 : 1e-12
      if (abs(want - got) > tol * abs(want) + 1e-30) bad = 1
    } else if (want + 0 != got + 0) bad = 1
    if (bad) { fails++; printf "FAIL line %d (%s): expected %s, got %s\n", NR, ty, want, got }
  }
  END {
    if (fails) { printf "%d/%d elements wrong\n", fails, NR; exit 1 }
    printf "ok: %d output elements of %d linalg.generic ops agree with the oracle\n", NR, k
  }'
