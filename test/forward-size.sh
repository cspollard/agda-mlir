#!/bin/sh
# Code size of forward-mode AD (Testing.Forward): for each case, the
# primal program p<k>, its forward derivative d<k> and its gradient g<k>
# (all after CSE in the emitter).  Counts the ops (lines with " = ")
# in each file, as emitted and after mlir-opt's cleanup and elementwise
# fusion (FUSE_PIPELINE), and counts linalg.generic ops after fusion.
set -eu
B=build/forward-size
mkdir -p $B
for m in primal forward reverse; do
  build/agda-mlir-gen forward-size $m > $B/$m.mlir
  eval "\"\$MLIR_OPT\" $B/$m.mlir $FUSE_PIPELINE" > $B/$m.fused.mlir
done
# per function: linalg.generic ops, and scalar arith/math ops (constants excluded)
count() {
  awk '
    /^ *func.func @/ { sub(/^ */, ""); split($2, a, "("); f = substr(a[1], 2); n[f] += 0; g[f] += 0 }
    /linalg.generic/ { g[f]++ }
    /(arith|math)\.[a-z_]+/ && !/arith.constant/ { n[f]++ }
    END { for (k in n) print k, g[k], n[k] }' "$1" | sort
}
for m in primal forward reverse; do
  count $B/$m.mlir > $B/$m.counts
  count $B/$m.fused.mlir > $B/$m.fused.counts
done
printf '%-4s %9s %7s | %9s %7s   (generics, scalar ops: emitted | after fusion)\n' func generics scalar generics scalar
for m in primal forward reverse; do
  join $B/$m.counts $B/$m.fused.counts | sort -V | awk '{ printf "%-4s %9d %7d | %9d %7d\n", $1, $2, $3, $4, $5 }'
done
