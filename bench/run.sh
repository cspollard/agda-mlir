#!/bin/sh
# One benchmark run: bench/run.sh PIPELINE N REPS -> seconds per call
# and three checked entries.  PIPELINE is loops or vector.
set -eu
P=$1; N=$2; R=$3
LLVM=${LLVM_BIN:-$(brew --prefix llvm)/bin}
B=build/bench-$P-$N
BUFFERIZE="--one-shot-bufferize=bufferize-function-boundaries function-boundary-type-conversion=identity-layout-map"
LOWER="--convert-linalg-to-loops --convert-vector-to-scf=full-unroll=true --convert-scf-to-cf --expand-strided-metadata --lower-affine
 --finalize-memref-to-llvm --convert-vector-to-llvm --convert-math-to-llvm --convert-arith-to-llvm
 --convert-index-to-llvm --convert-func-to-llvm --convert-cf-to-llvm --convert-ub-to-llvm --reconcile-unrealized-casts"
case $P in
  loops)  SCHED="" ;;
  vector)
    # Cache tiles no larger than the matrix (sizes must divide evenly).
    min() { if [ "$1" -lt "$2" ]; then echo "$1"; else echo "$2"; fi; }
    sed "s/tile_sizes \[64, 256, 256\]/tile_sizes [$(min 64 "$N"), $(min 256 "$N"), $(min 256 "$N")]/" \
      bench/matmul.transform.mlir > $B.transform.mlir
    SCHED="--transform-preload-library=transform-library-paths=$B.transform.mlir --transform-interpreter --canonicalize --cse" ;;
esac
build/agda-mlir-gen bench-matmul "$N" "$R" > $B.mlir
# shellcheck disable=SC2086
"$LLVM/mlir-opt" $B.mlir $SCHED "$BUFFERIZE" $LOWER | "$LLVM/mlir-translate" --mlir-to-llvmir -o $B.ll
"$LLVM/clang" -O3 -Wno-override-module $B.ll runtime/rt.c -o $B.exe
./$B.exe
