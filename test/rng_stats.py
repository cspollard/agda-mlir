# Statistical smoke tests of the samplers (NN.Random), on the output of
# `agda-mlir-gen rng-stats` (Testing.RNG.stats, key 2024, 10^5 samples):
#  * a NumPy replay of the hash and of every sampler, which must agree
#    bit for bit with the program's output;
#  * means and variances within 5 standard errors, chi-square tests over
#    16 (uniforms, top and low bits) and 10 (integers) bins between the
#    0.1% and 99.9% quantiles, and lag-1 and cross-stream correlations
#    below 5/sqrt(n);
#  * normal samples (Box-Muller, keys 2025 at f32 and 2026 at f64, both
#    partners): a NumPy replay within an absolute tolerance (2e-6 at
#    f32, 1e-13 at f64: NumPy's log, sqrt, cos and sin are not libm's
#    bit for bit), mean, variance, skewness and excess kurtosis within
#    5 standard errors, chi-square over 14 bins of width 0.5 on
#    [-3, 3] (and two tails) against the normal CDF, the range, and
#    the correlation of the partners and lag-1 below 5/sqrt(n).
# The key is fixed, so the outcome is deterministic.
import sys, os
import numpy as np

d = sys.argv[1]
def load(name, dtype):
    txt = open(os.path.join(d, name)).read().replace(",", " ").split()
    if dtype in (np.float32, np.float64):
        return np.array([float(t) for t in txt]).astype(dtype)
    return np.array([int(t) for t in txt], dtype=np.int64).astype(np.uint32)

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rng_replay import h, box_muller

n = 100000
c = np.arange(n, dtype=np.uint32)
key = 2024
k1, k2 = int(h(key, 0)), int(h(key, 1))
u32 = (h(k1, c) >> np.uint32(8)).astype(np.float32) / np.float32(2 ** 24)
a, b = h(k2, 2 * c) >> np.uint32(5), h(k2, 2 * c + 1) >> np.uint32(6)
u64 = (a.astype(np.float64) * 67108864.0 + b.astype(np.float64)) / 9007199254740992.0
ints = h(key, c) % np.uint32(10)
uk = (h(key, c) >> np.uint32(8)).astype(np.float32) / np.float32(2 ** 24)
bern = (uk < np.float32(3) / np.float32(10)).astype(np.float32)

want = {"bits-i32.csv": (h(key, c), np.uint32), "split1-i32.csv": (np.array([k1], np.uint32), np.uint32),
        "split2-i32.csv": (np.array([k2], np.uint32), np.uint32), "u32-f32.csv": (u32, np.float32),
        "u64-f64.csv": (u64, np.float64), "int-i32.csv": (ints, np.uint32), "bern-f32.csv": (bern, np.float32)}
n32 = box_muller(np.float32, 2025, n)
n64 = box_muller(np.float64, 2026, n)
approx = {"normal-f32.csv": (n32[0], np.float32, 2e-6), "normal2-f32.csv": (n32[1], np.float32, 2e-6),
          "normal-f64.csv": (n64[0], np.float64, 1e-13), "normal2-f64.csv": (n64[1], np.float64, 1e-13)}

fails = 0
for name, (w, ty, tol) in approx.items():
    got = load(name, ty)
    dev = np.abs(got.astype(np.float64) - w.astype(np.float64)).max() if got.shape == w.shape else np.inf
    if not dev <= tol:
        fails += 1
        print(f"FAIL {name}: differs from the NumPy replay by {dev:.3g} > {tol:g}")
    print(f"replay {name}: max |diff| {dev:.2e} (tolerance {tol:g})")
for name, (w, ty) in want.items():
    got = load(name, ty)
    if got.shape != w.shape or not np.array_equal(got, w):
        fails += 1
        bad = np.flatnonzero(got != w) if got.shape == w.shape else []
        print(f"FAIL {name}: differs from the NumPy replay ({len(bad)} values)")
print(f"replay: {sum(len(v[0]) for v in want.values())} values checked bit for bit against NumPy")

def ok(name, cond, msg):
    global fails
    print(("ok  " if cond else "FAIL") + f" {name}: {msg}")
    if not cond:
        fails += 1

se = 5 / np.sqrt(n)
CHI = {15: (3.48, 37.70), 9: (1.15, 27.88)}   # 0.1% and 99.9% quantiles
def chi2(counts):
    e = counts.sum() / len(counts)
    return ((counts - e) ** 2 / e).sum()
def uniform_checks(name, u):
    m, v = u.mean(), u.var()
    ok(name + " mean", abs(m - 0.5) < 5 * np.sqrt(1 / 12 / n), f"{m:.5f} (0.5)")
    ok(name + " variance", abs(v - 1 / 12) < 5 * np.sqrt((1 / 80 - 1 / 144) / n), f"{v:.5f} ({1/12:.5f})")
    x = chi2(np.bincount(np.floor(u * 16).astype(int), minlength=16))
    ok(name + " chi2(16 bins)", CHI[15][0] < x < CHI[15][1], f"{x:.2f}, df 15")
    r = np.corrcoef(u[:-1], u[1:])[0, 1]
    ok(name + " lag-1 correlation", abs(r) < se, f"{r:+.5f}")
    ok(name + " range", u.min() >= 0 and u.max() < 1, f"[{u.min():.3g}, {u.max():.9g}]")

u32g, u64g = load("u32-f32.csv", np.float32).astype(np.float64), load("u64-f64.csv", np.float64)
uniform_checks("u32", u32g)
uniform_checks("u64", u64g)
r = np.corrcoef(u32g, u64g)[0, 1]
ok("split streams correlation", abs(r) < se, f"{r:+.5f}")
bg = load("bits-i32.csv", np.uint32)
for nm, v in (("top 4 bits", bg >> np.uint32(28)), ("low 4 bits", bg & np.uint32(15))):
    x = chi2(np.bincount(v.astype(int), minlength=16))
    ok("bits " + nm + " chi2", CHI[15][0] < x < CHI[15][1], f"{x:.2f}, df 15")
ig = load("int-i32.csv", np.uint32).astype(int)
x = chi2(np.bincount(ig, minlength=10))
ok("int[0,10) chi2", ig.max() < 10 and CHI[9][0] < x < CHI[9][1], f"{x:.2f}, df 9")
bm = load("bern-f32.csv", np.float32).mean()
ok("bernoulli(0.3) mean", abs(bm - 0.3) < 5 * np.sqrt(0.21 / n), f"{bm:.5f}")

from math import erf, sqrt
edges = [-np.inf] + [x / 2 for x in range(-6, 7)] + [np.inf]
Phi = lambda x: 0.0 if x == -np.inf else 1.0 if x == np.inf else 0.5 * (1 + erf(x / sqrt(2)))
probs = np.array([Phi(b) - Phi(a) for a, b in zip(edges[:-1], edges[1:])])
def normal_checks(name, z, bound):
    m, v = z.mean(), z.var()
    sk = ((z - m) ** 3).mean() / v ** 1.5
    ku = ((z - m) ** 4).mean() / v ** 2 - 3
    ok(name + " mean", abs(m) < 5 / np.sqrt(n), f"{m:+.5f}")
    ok(name + " variance", abs(v - 1) < 5 * np.sqrt(2 / n), f"{v:.5f}")
    ok(name + " skewness", abs(sk) < 5 * np.sqrt(6 / n), f"{sk:+.5f}")
    ok(name + " excess kurtosis", abs(ku) < 5 * np.sqrt(24 / n), f"{ku:+.5f}")
    counts = np.histogram(z, bins=edges)[0]
    e = n * probs
    x = ((counts - e) ** 2 / e).sum()
    ok(name + " chi2(14 bins, normal CDF)", 2.62 < x < 34.53, f"{x:.2f}, df 13")
    r = np.corrcoef(z[:-1], z[1:])[0, 1]
    ok(name + " lag-1 correlation", abs(r) < se, f"{r:+.5f}")
    ok(name + " range", np.abs(z).max() <= bound, f"[{z.min():.4f}, {z.max():.4f}]")
for ty, tag, bound in ((np.float32, "f32", 5.78), (np.float64, "f64", 8.58)):
    z, z2 = (load(f"{nm}-{tag}.csv", ty).astype(np.float64) for nm in ("normal", "normal2"))
    normal_checks("normal " + tag, z, bound)
    normal_checks("normal' " + tag, z2, bound)
    r = np.corrcoef(z, z2)[0, 1]
    ok(f"normal {tag} partners correlation", abs(r) < se, f"{r:+.5f}")
if fails:
    sys.exit(1)
