# Statistical smoke tests of the 60000-element Feistel permutations
# (Testing.Perm.big, 8 rounds), as used to shuffle MNIST: for each table
# sigma (240x250 and 600x100, keys 42, 0, 2^32 - 1, and the epoch keys
# of training):
#  * correlation of p and sigma(p) below 5/sqrt(N);
#  * fixed points (Poisson(1)): at most 8; cycles (mean ln N + 0.58,
#    variance about ln N): within 5 standard deviations;
#  * a chi-square of the 20x20 table of (p, sigma(p)) by twentieths
#    (where a block of the data goes) between the 0.1% and 99.9%
#    quantiles (df 361, Wilson-Hilferty);
#  * consecutive indices p, p + 1 that land in the same batch of 100:
#    about 1 in 600 (59999 pairs, within 5 standard deviations);
# and between two keys (42 and 0; epochs 0 and 1) the correlation and
# the 20x20 chi-square of (sigma1(p), sigma2(p)).  Deterministic: the
# keys are fixed.
#
#   python3 test/perm_stats.py DIR
import os, sys
import numpy as np

d = sys.argv[1]
N = 60000
def load(name):
    return np.array(open(os.path.join(d, name)).read().replace(",", " ").split(), dtype=np.int64)

fails = 0
def ok(name, cond, msg):
    global fails
    print(("ok  " if cond else "FAIL") + f" {name}: {msg}")
    if not cond:
        fails += 1

def chi_bounds(k, z=3.0902):
    return tuple(k * (1 - 2 / (9 * k) + s * z * np.sqrt(2 / (9 * k))) ** 3 for s in (-1, 1))
LO, HI = chi_bounds(19 * 19)

def grid_chi2(u, v):
    t = np.zeros((20, 20)); np.add.at(t, (u * 20 // N, v * 20 // N), 1)
    e = N / 400
    return ((t - e) ** 2 / e).sum()

def cycles(s):
    seen, c = np.zeros(N, bool), 0
    for i in range(N):
        if not seen[i]:
            c += 1
            j = i
            while not seen[j]:
                seen[j] = True; j = s[j]
    return c

p = np.arange(N)
tables = {}
for tag in ("k42", "k0", "kmax", "e0", "e1"):
    for a, b in ((240, 250), (600, 100)):
        f = f"perm-{tag}-{a}x{b}-r8-i32.csv"
        if not os.path.exists(os.path.join(d, f)):
            continue
        s = load(f); tables[(tag, a)] = s
        nm = f"{tag} {a}x{b}"
        r = np.corrcoef(p, s)[0, 1]
        ok(nm + " corr(p, sigma p)", abs(r) < 5 / np.sqrt(N), f"{r:+.5f}")
        fx = int((s == p).sum())
        ok(nm + " fixed points", fx <= 8, f"{fx}")
        c, mu = cycles(s), np.log(N) + 0.5772
        ok(nm + " cycles", abs(c - mu) < 5 * np.sqrt(np.log(N)), f"{c} (mean {mu:.1f})")
        x = grid_chi2(p, s)
        ok(nm + " chi2(20x20 blocks)", LO < x < HI, f"{x:.1f}, df 361, [{LO:.0f}, {HI:.0f}]")
        same = int((s[:-1] // 100 == s[1:] // 100).sum())
        m = (N - 1) * 99 / (N - 1)
        ok(nm + " neighbours in one batch", abs(same - m) < 5 * np.sqrt(m), f"{same} (mean {m:.0f})")
for (t1, a1), (t2, a2) in ((("k42", 240), ("k0", 240)), (("k42", 600), ("k0", 600)), (("e0", 600), ("e1", 600))):
    if (t1, a1) in tables and (t2, a2) in tables:
        s1, s2 = tables[(t1, a1)], tables[(t2, a2)]
        r = np.corrcoef(s1, s2)[0, 1]
        ok(f"{t1}/{t2} {a1} correlation", abs(r) < 5 / np.sqrt(N), f"{r:+.5f}")
        x = grid_chi2(s1, s2)
        ok(f"{t1}/{t2} {a1} chi2(20x20)", LO < x < HI, f"{x:.1f}")
if fails:
    sys.exit(1)
