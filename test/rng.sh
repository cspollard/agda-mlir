#!/bin/sh
# Pseudo-random numbers (NN.Random) and integer bit operations.
#  1. rng: bit operations on edge values and the samplers on small
#     shapes; the executable's files must equal the reference handler's
#     bit for bit, normal samples within a tolerance (test/rng_compare.py).
#  2. rng-stats: 10^5 samples of each sampler, replayed in NumPy bit for
#     bit (normals: within a tolerance; test/rng_replay.py), and
#     statistical smoke tests (test/rng_stats.py).
set -eu
B=build/rng
rm -rf $B; mkdir -p $B
build/agda-mlir-gen rng          > $B.mlir
build/agda-mlir-gen rng-expected > $B.expected
eval "\"\$MLIR_OPT\" $B.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $B.ll
test/cc.sh $B.ll $B.exe
set +e
./$B.exe > $B.stdout 2> $B.stderr
code=$?
set -e
printf "rng: "
python3 test/rng_compare.py $B.expected $B.stdout $B.stderr $code

S=build/rng-stats
rm -rf $S; mkdir -p $S
build/agda-mlir-gen rng-stats > $S.mlir
eval "\"\$MLIR_OPT\" $S.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $S.ll
test/cc.sh $S.ll $S.exe
./$S.exe > /dev/null
echo "rng-stats:"
python3 test/rng_stats.py $S
