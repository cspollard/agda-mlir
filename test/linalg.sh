#!/bin/sh
# M3 test: tensor contractions (Signature.Linalg) emitted as
# linalg.generic must bufferize, lower to loops and run, and every
# output element must agree with the oracle.  Inputs are small integers;
# integers are compared exactly, floats to a relative tolerance.
set -eu
B=build/linalg
mkdir -p build
build/agda-mlir-gen linalg          > $B.mlir
build/agda-mlir-gen linalg-expected > $B.expected
eval "\"\$MLIR_OPT\" $B.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $B.ll
test/cc.sh $B.ll $B.exe
./$B.exe > $B.actual

# The schedule leaves an op alone whose output map is not a plain
# projection of the loops (a window scatter, output map d2 + d3 and the
# like) and still tiles and vectorizes an ordinary contraction with the
# same loops.  Compared on the IR before and after the schedule:
#  * the generics with a `+` in their output map (the scatters) are
#    unchanged by the schedule (same loops, maps and operand types);
#  * of the generics with loops (parallel, parallel, reduction x 3) and
#    with loops (parallel x 4, reduction x 3) (the schedule's dense-layer
#    and convolution patterns), only the scatters are left, and fewer
#    than before.
PRE=$B.pre.mlir; POST=$B.post.mlir
eval "\"\$MLIR_OPT\" $B.mlir $FUSE_PIPELINE --mlir-print-local-scope" > $PRE
eval "\"\$MLIR_OPT\" $B.mlir $FUSE_PIPELINE $SCHEDULE_PIPELINE --mlir-print-local-scope" > $POST
# generics, one per line, without SSA names and the schedule's bookkeeping
# attribute; with an optional filter on the iterator types
gens() {  # file, iterator-types substring ("" for all), window-only (0/1)
  awk -v its="$2" -v win="$3" '
    /linalg\.generic/ {
      l = $0
      if (its != "" && index(l, its) == 0) next
      m = l; sub(/.*indexing_maps = \[/, "", m); sub(/\], iterator_types.*/, "", m)
      n = split(m, a, "affine_map<")
      isw = (a[n] ~ /->.*\+/)
      if (win == 1 && !isw) next
      if (win == 0 && isw) next
      sub(/ attrs =  \{agda\.out = affine_map<[^}]*\}/, "", l)
      gsub(/%[A-Za-z0-9_#]+/, "%", l)
      sub(/^ */, "", l)
      print l
    }' "$1"
}
T5='["parallel", "parallel", "reduction", "reduction", "reduction"]'
T7='["parallel", "parallel", "parallel", "parallel", "reduction", "reduction", "reduction"]'
gens $PRE "" 1 | sort > $B.win.pre
gens $POST "" 1 | sort > $B.win.post
W=$(wc -l < $B.win.pre)
if [ "$W" -lt 5 ] || ! cmp -s $B.win.pre $B.win.post; then
  echo "FAIL: the schedule changed a window scatter ($W of them before it)"; diff $B.win.pre $B.win.post | head -5; exit 1
fi
for T in "$T5" "$T7"; do
  PRE_N=$(gens $PRE "$T" 2 | wc -l); POST_N=$(gens $POST "$T" 2 | wc -l)
  PW=$(gens $POST "$T" 1 | wc -l); PN=$(gens $POST "$T" 0 | wc -l)
  if [ "$PN" -ne 0 ] || [ "$PW" -lt 1 ] || [ "$POST_N" -ge "$PRE_N" ]; then
    echo "FAIL: loops $T: $PRE_N generics before the schedule, $POST_N after ($PW window, $PN other)"; exit 1
  fi
done
echo "ok: the schedule leaves $W window scatters untouched and tiles the contractions with their loops"
K=$(grep -c 'linalg.generic' $B.mlir)
paste -d ' ' $B.expected $B.actual | awk -v k="$K" '
  function abs(x) { return x < 0 ? -x : x }
  NF != 3 { fails++; printf "FAIL line %d: %s\n", NR, $0; next }
  {
    ty = $1; want = $2; got = $3; bad = 0
    if (ty == "f32" || ty == "f64") {
      # relative tolerance (exp, division and f32 rounding)
      tol = (ty == "f32") ? 1e-5 : 1e-12
      if (abs(want - got) > tol * abs(want) + 1e-30) bad = 1
    } else if (want + 0 != got + 0) bad = 1
    if (bad) { fails++; printf "FAIL line %d (%s): expected %s, got %s\n", NR, ty, want, got }
  }
  END {
    if (fails) { printf "%d/%d elements wrong\n", fails, NR; exit 1 }
    printf "ok: %d output elements of %d linalg.generic ops agree with the oracle\n", NR, k
  }'
