#!/bin/sh
# M4/M5 tests: effectful programs (Testing.IO: control flow and files;
# Testing.TensorIO: tensor CSV output and input) emitted with scf
# control flow and rt_* I/O calls must produce the world the reference
# handler predicts: the same stdout, stderr, file contents and exit
# code.  Each program writes its files under build/<name>/.
set -eu
for P in io tio; do
  B=build/$P
  rm -rf $B; mkdir -p $B
  build/agda-mlir-gen $P            > $B.mlir
  build/agda-mlir-gen $P-expected   > $B.expected
  "$MLIR_OPT" $B.mlir $LINALG_PIPELINE | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $B.ll
  "$CLANG" -Wno-override-module $B.ll runtime/rt.c -o $B.exe
  set +e
  ./$B.exe > $B.stdout 2> $B.stderr
  code=$?
  set -e
  printf "%s: " $P
  python3 test/io_compare.py $B.expected $B.stdout $B.stderr $code
done
