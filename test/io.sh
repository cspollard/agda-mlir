#!/bin/sh
# M4 test: an effectful program (Testing.IO) emitted with scf control
# flow and rt_* I/O calls must produce the world the reference handler
# predicts: the same stdout, stderr, file contents and exit code.
set -eu
B=build/io
rm -rf $B; mkdir -p $B
build/agda-mlir-gen io          > $B.mlir
build/agda-mlir-gen io-expected > $B.expected
"$MLIR_OPT" $B.mlir $LINALG_PIPELINE | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $B.ll
"$CLANG" -Wno-override-module $B.ll runtime/rt.c -o $B.exe
set +e
./$B.exe > $B.stdout 2> $B.stderr
code=$?
set -e
python3 test/io_compare.py $B.expected $B.stdout $B.stderr $code
