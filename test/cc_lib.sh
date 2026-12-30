#!/bin/sh
# LLVM IR to shared library:  test/cc_lib.sh IN.ll OUT.dylib|.so
# Uses opt -O3, llc -O3 -mcpu=native -fp-contract=fast -relocation-model=pic,
# and clang -shared.  Set USE_OMP=1 to link LLVM's libomp.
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
"$CLANG" -shared -O2 "$2.o" runtime/rt.c $OMP_FLAGS -o "$2" -lm
rm -f "$2.opt.ll" "$2.o"
