#!/bin/sh
# The comparisons themselves can fail: test/close.awk and
# test/io_compare.py's token comparison on non-finite values.
set -eu
out=$(awk "$(cat test/close.awk)"'
  { got = differ($1, $2, 1e-9) ? "differ" : "same"
    if (got != $3) { bad++; printf "FAIL %s vs %s: %s, not %s\n", $1, $2, got, $3 } }
  END { if (bad) exit 1; printf "ok: %d comparisons\n", NR }' <<'CASES'
1.0 1.0 same
1.0 1.5 differ
1.0 nan differ
NaN 1.0 differ
NaN nan same
NaN -nan same
5 inf differ
Infinity inf same
-Infinity -inf same
Infinity -inf differ
1.0 abc differ
CASES
) || { echo "$out"; exit 1; }
echo "$out"
"${PYTHON:-python3}" - <<'PY'
import sys
sys.path.insert(0, "test")
from io_close import same
cases = [("1.0", "1.0", True), ("1.0", "nan", False), ("NaN", "nan", True),
         ("5", "inf", False), ("Infinity", "inf", True), ("Infinity", "-inf", False)]
bad = [c for c in cases if same(c[0], c[1]) != c[2]]
if bad:
    sys.exit(f"FAIL io_close: {bad}")
print(f"ok: {len(cases)} token comparisons")
PY
