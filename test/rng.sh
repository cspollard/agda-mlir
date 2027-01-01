#!/bin/sh
# Pseudo-random numbers (NN.Random) and integer bit operations.
#  1. rng: bit operations on edge values and the samplers on small
#     shapes; the executable's files must equal the reference handler's
#     bit for bit, normal samples within a tolerance (test/rng_compare.py).
#  2. rng-stats: 10^5 samples of each sampler, replayed in NumPy bit for
#     bit (normals: within a tolerance; test/rng_replay.py), and
#     statistical smoke tests (test/rng_stats.py).
#  3. perm, 4. perm-big: Feistel permutations and the gather (below).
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
"${PYTHON:-python3}" test/rng_compare.py $B.expected $B.stdout $B.stderr $code

S=build/rng-stats
rm -rf $S; mkdir -p $S
build/agda-mlir-gen rng-stats > $S.mlir
eval "\"\$MLIR_OPT\" $S.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $S.ll
test/cc.sh $S.ll $S.exe
./$S.exe > /dev/null
echo "rng-stats:"
"${PYTHON:-python3}" test/rng_stats.py $S

# 3. perm: Feistel permutations (NN.Random.permutation, permutationRow),
#    foldInT, scalarT and the data-dependent gather (Testing.Perm):
#    the executable's files must equal the reference handler's bit for
#    bit, and every permutation must list each index exactly once and
#    equal the NumPy replay (test/perm_check.py).
P=build/perm
rm -rf $P; mkdir -p $P
build/agda-mlir-gen perm          > $P.mlir
build/agda-mlir-gen perm-expected > $P.expected
eval "\"\$MLIR_OPT\" $P.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $P.ll
test/cc.sh $P.ll $P.exe
set +e
./$P.exe > $P.stdout 2> $P.stderr
code=$?
set -e
printf "perm: "
"${PYTHON:-python3}" test/rng_compare.py $P.expected $P.stdout $P.stderr $code
"${PYTHON:-python3}" test/perm_check.py $P

# 4. perm-big: the 60000-element permutations (240x250, 600x100; three
#    keys and the MNIST epoch keys), too big for the oracle: bijections
#    equal to the NumPy replay (test/perm_check.py) and statistical
#    smoke tests (test/perm_stats.py).
Q=build/perm-big
rm -rf $Q; mkdir -p $Q
build/agda-mlir-gen perm-big > $Q.mlir
eval "\"\$MLIR_OPT\" $Q.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $Q.ll
test/cc.sh $Q.ll $Q.exe
./$Q.exe > /dev/null
"${PYTHON:-python3}" test/perm_check.py $Q
echo "perm-big:"
"${PYTHON:-python3}" test/perm_stats.py $Q
