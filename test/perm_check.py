# Checks of the shuffling outputs of Testing.Perm (build/perm), beyond
# their bit-for-bit agreement with the oracle (test/rng_compare.py):
#  * every perm-<key>-<a>x<b>-r<r>-i32.csv lists each of 0 .. a*b - 1
#    exactly once, and equals the NumPy replay of the Feistel network
#    (test/rng_replay.py: permutation);
#  * every permrow-<key>-<a>x<b>-j<j>-r<r>-i32.csv (a row of a 60000-
#    element permutation) equals row j of the replay;
#  * the rows of 7x11 computed one per loop iteration (permutationRow,
#    the row index from the loop index) equal the table; foldInT equals
#    foldIn;
#  * the gathers equal NumPy's x[min(idx, n)] (indices unsigned).
#
#   python3 test/perm_check.py DIR
import os, re, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rng_replay import permutation, foldin

d = sys.argv[1]
# The keys by tag; e<n> are MNIST training's epoch keys (seed 0).
KEYS = {"k42": 42, "k0": 0, "kmax": 4294967295, "e0": foldin(foldin(0, 2), 0), "e1": foldin(foldin(0, 2), 1)}
def load(name, dtype=np.int64):
    txt = open(os.path.join(d, name)).read().replace(",", " ").split()
    return np.array([float(t) if dtype != np.int64 else int(t) for t in txt], dtype=dtype)

fails, perms, n = 0, 0, 0
def fail(msg):
    global fails
    fails += 1
    print("FAIL " + msg)

for f in sorted(os.listdir(d)):
    m = re.match(r"perm-([a-z]\w*?)-(\d+)x(\d+)-r(\d+)-i32\.csv$", f)
    if not m:
        continue
    k, a, b, r = KEYS[m.group(1)], int(m.group(2)), int(m.group(3)), int(m.group(4))
    p = load(f)
    perms += 1; n += len(p)
    if not np.array_equal(np.sort(p), np.arange(a * b)):
        fail(f"{f}: not a permutation of 0..{a * b - 1}")
    if not np.array_equal(p, permutation(k, a, b, r)):
        fail(f"{f}: differs from the NumPy replay")
    if r == 0 and not np.array_equal(p, np.arange(a * b)):
        fail(f"{f}: 0 rounds is not the identity")

rows_n = 0
for f in sorted(os.listdir(d)):
    m = re.match(r"permrow-([a-z]\w*?)-(\d+)x(\d+)-j(\d+)-r(\d+)-i32\.csv$", f)
    if not m:
        continue
    k, a, b, j, r = (KEYS[m.group(1)],) + tuple(int(m.group(i)) for i in range(2, 6))
    rows_n += 1
    if not np.array_equal(load(f), permutation(k, a, b, r)[j * b:(j + 1) * b]):
        fail(f"{f}: differs from the NumPy replay")

extras = os.path.exists(os.path.join(d, "permrow-k42-7x11-r8-i32.csv"))
if extras:
    rows = load("permrow-k42-7x11-r8-i32.csv")
    if not np.array_equal(rows, load("perm-k42-7x11-r8-i32.csv")):
        fail("permutationRow rows differ from the table")
    if not (load("foldin-k42-n5-i32.csv")[0] % 2**32 == load("foldinT-k42-n5-i32.csv")[0] % 2**32 == foldin(42, 5)):
        fail("foldInT differs from foldIn")

    def U(v):  # an integer read back, as unsigned
        return np.asarray(v) % 2**64
    x = np.array([[0.5, -1.25, 3], [1e-05, 2.5, -0.0], [7, 8, 9.75], [-3.5, 0.125, 1e10], [42, -42, 0.1]])
    i32 = np.array([0, 4, 2, 5, 7, 100, -1, -2147483648]) % 2**32
    i64 = U(np.array([1, 0, 3, -1, 9223372036854775807, 2], dtype=object))
    v = np.array([10, -20, 30, 2147483647])
    x15 = np.arange(30).reshape(15, 2)
    want = {
        "gather-rows-f32.csv": (x[np.minimum(i32, 4)].astype(np.float32), np.float32),
        "gather-vec-i32.csv": (v[np.minimum(i64, 3).astype(np.int64)], np.int64),
        "gather-rank0-f64.csv": (x[2], np.float64),
        "gather-loop-f32.csv": (x[np.minimum(np.arange(6), 4)].astype(np.float32), np.float32),
        "gather-perm-f32.csv": (x15[permutation(42, 3, 5)].astype(np.float32), np.float32),
    }
    for f, (w, ty) in want.items():
        got = load(f, ty if ty != np.int64 else np.int64)
        if got.shape != w.ravel().shape or not np.array_equal(got, w.ravel().astype(ty)):
            fail(f"{f}: differs from NumPy's gather")
if fails:
    sys.exit(1)
print(f"perm: {perms} permutations ({n} indices) are bijections and equal the NumPy replay"
      + (f", {rows_n} rows of 60000-element ones equal it" if rows_n else "")
      + ("; rows, foldInT and gathers check" if extras else ""))
