#!/bin/sh
# M2 exit test: random well-typed programs must (1) pass mlir-opt and
# lower to an executable, and (2) agree with the reference semantics at
# the oracle model: integers exactly (the oracle computes in ℤ/2^b, as
# the machine does), floats up to relative tolerance (up to rounding;
# the oracle computes in double, f32 code rounds at every op).
#
#   test/random.sh N SEED
set -eu
N=${1:-200}; SEED=${2:-1}
B=build/random
mkdir -p build
build/agda-mlir-gen random "$N" "$SEED"   > $B.mlir
build/agda-mlir-gen expected "$N" "$SEED" > $B.expected
"$MLIR_OPT" $B.mlir $PIPELINE | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $B.ll
"$CLANG" -Wno-override-module $B.ll runtime/rt.c -o $B.exe -lm
./$B.exe > $B.actual
paste -d ' ' $B.expected $B.actual | awk -v n="$N" '
  function abs(x) { return x < 0 ? -x : x }
  {
    ty = $1; want = $2; got = $3; bad = 0
    if (ty == "f32" || ty == "f64") {
      tol = (ty == "f32") ? 1e-5 : 1e-12
      d = abs(want - got); m = abs(want) > 1 ? abs(want) : 1
      if (d / m > tol) bad = 1
    } else if (want != got) bad = 1
    if (bad) { fails++; printf "FAIL t%d (%s): expected %s, got %s\n", NR-1, ty, want, got }
  }
  END {
    if (NR != n) { printf "FAIL: %d results for %d programs\n", NR, n; exit 1 }
    if (fails) { printf "%d/%d failed\n", fails, n; exit 1 }
    printf "ok: %d random programs verified and agree with the oracle\n", n
  }'
