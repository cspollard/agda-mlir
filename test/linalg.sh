#!/bin/sh
# M3 test: tensor contractions (Signature.Linalg) emitted as
# linalg.generic must bufferize, lower to loops and run, and every
# output element must equal the oracle's.  Inputs are small integers,
# so the comparison is exact for floats too.
set -eu
B=build/linalg
mkdir -p build
build/agda-mlir-gen linalg          > $B.mlir
build/agda-mlir-gen linalg-expected > $B.expected
"$MLIR_OPT" $B.mlir $LINALG_PIPELINE | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $B.ll
"$CLANG" -Wno-override-module $B.ll runtime/rt.c -o $B.exe
./$B.exe > $B.actual
K=$(grep -c 'linalg.generic' $B.mlir)
paste -d ' ' $B.expected $B.actual | awk -v k="$K" '
  NF != 2 { fails++; printf "FAIL line %d: %s\n", NR, $0; next }
  $1 + 0 != $2 + 0 { fails++; printf "FAIL line %d: expected %s, got %s\n", NR, $1, $2 }
  END {
    if (fails) { printf "%d/%d elements wrong\n", fails, NR; exit 1 }
    printf "ok: %d output elements of %d linalg.generic ops agree with the oracle\n", NR, k
  }'
