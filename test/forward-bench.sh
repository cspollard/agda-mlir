#!/bin/sh
# Run time of forward-mode AD (Testing.ForwardBench): for each workload,
# the primal program and the derivative under three compilations of
# AD.Forward.Linalg (A: separate primal/tangent maps; B: one two-result
# map; C: the shipped rules with two-accumulator reductions), all through
# the fused pipeline and clang -O3.  Prints seconds per call and the
# ratio to the primal.  One job at a time.
#   MLIR_OPT MLIR_TRANSLATE LINALG_PIPELINE CLANG are taken from the
#   environment (make bench-forward); WORKLOADS selects (default: all).
set -eu
mkdir -p build/scratch
N=$(build/agda-mlir-gen forward-bench-names | grep -c .)
WORKLOADS=${WORKLOADS:-$(seq 0 $((N - 1)))}
for w in $WORKLOADS; do
  name=$(build/agda-mlir-gen forward-bench-names | sed -n "$((w + 1))p")
  echo "== $w: $name"
  base=""
  for v in primal A B C; do
    f=build/scratch/fb-$w-$v
    build/agda-mlir-gen forward-bench "$w" "$v" > $f.mlir
    eval "\"\$MLIR_OPT\" $f.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $f.ll
    test/cc.sh $f.ll $f.exe
    out=$(./$f.exe)
    t=$(echo "$out" | sed -n 1p)
    [ "$v" = primal ] && base=$t
    first=$(echo "$out" | tail -1)
    awk -v v="$v" -v t="$t" -v b="$base" -v f="$first" \
      'BEGIN { printf "  %-6s %10.3f ms   x%-6.2f  first result %s\n", v, t * 1000, t / b, f }'
  done
done
