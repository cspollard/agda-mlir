#!/bin/sh
# LLVM IR to executable:  test/cc.sh IN.ll OUT.exe
# opt -O3, then llc for the host CPU with fused multiply-adds allowed
# (clang does not pass -ffp-contract=fast on to IR input, so the
# vectorised matmul tiles would stay multiply-then-add), then link with
# the C runtime.  Float results move in the last bit at most (a fused
# multiply-add rounds once); that is the "up to float precision" the
# project promises for emitted code.  CLANG must point into the LLVM
# release that opt and llc come from.
set -eu
BIN=$(dirname "$CLANG")
LIB=$(dirname "$BIN")/lib
"$BIN/opt" -O3 -S "$1" -o "$2.opt.ll"
"$BIN/llc" -O3 -mcpu=native -fp-contract=fast -relocation-model=pic -filetype=obj "$2.opt.ll" -o "$2.o"
OMP_FLAGS=""
if [ "${USE_OMP:-0}" = "1" ]; then
  OMP_FLAGS="-L$LIB -Wl,-rpath,$LIB -lomp"
fi
# shellcheck disable=SC2086
"$CLANG" -O2 "$2.o" runtime/rt.c $OMP_FLAGS -o "$2" -lm
rm -f "$2.opt.ll" "$2.o"
