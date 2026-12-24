# How often do the hypotheses of NN.CNN.Deriv.cnn-gradient hold in the
# training run of `make mnist-train-cnn`?  Counts zero ReLU inputs
# (NoKink), pooling windows by kind of maximum (UniformWindows) and rows
# of logits with a negative or tied maximum (UniformRows).
#
#   python3 -I test/cnn_hypotheses.py replay DIR OUT      (minutes, once)
#   python3 -I test/cnn_hypotheses.py points DIR OUT [BATCHES]
#   python3 -I test/cnn_hypotheses.py steps DIR OUT [STRIDE]
#
# DIR is build/mnist/trained_cnn, OUT a cache (build/scratch/cnn-hyp).
#   replay  runs the NumPy replay of test/mnist_train_cnn_check.py itself
#           and saves the parameters before every step, and the batches.
#   points  the hypotheses at some steps' parameters, on the first
#           BATCHES minibatches of training; the emitted gradient against
#           one-sided difference quotients.
#   steps   every STRIDE-th step on its own minibatch: at its parameters,
#           and along the segment to the next step's.
# points and steps first run selftest: inputs with known counts.
#
# The ReLU inputs are exact: pixels are integers and parameters float32,
# so 255 * 2^q * (convolution + bias) is an integer, held in int64.  The
# float32 values are those of test/cnn_ref.py.
import os, sys
from itertools import combinations
import numpy as np
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
from cnn_ref import conv, logits, pool

F, M, EPOCHS, BATCH, LR = 8, 10, 5, 100, 0.2     # as test/mnist_train_cnn.sh
NAMES = ("k", "kb", "w", "wb")
PAIRS = list(combinations(range(4), 2))

def replay(d, out):
    # The replay updates the arrays of `init` in place and calls `patches`
    # once a step, on the minibatch: record both there.
    path = f"{here}/mnist_train_cnn_check.py"
    sys.argv = [path, d, str(EPOCHS), str(BATCH), "1", "5", "0", ""]
    G = {"__file__": path}
    exec(open(path).read().split("\nwant = replay()")[0], G)
    seen, rows, patches, perm = [], [], G["patches"], G["permutation"]
    def record():
        seen.append([a.copy() for a in G["init"]])
    def patches_(x):
        record(); return patches(x)
    def perm_(*a):
        rows.append(perm(*a)); return rows[-1]
    G["patches"], G["permutation"] = patches_, perm_
    G["replay"](); record()
    np.savez(f"{out}/replay.npz", rows=np.concatenate(rows).reshape(-1, BATCH),
             **{n: np.stack(a) for n, a in zip(NAMES, zip(*seen))})
    np.save(f"{out}/train_x.npy", np.loadtxt(f"{d}/train_x.csv", delimiter=",", dtype=np.uint8).reshape(-1, 28, 28))
    np.save(f"{out}/train_y.npy", np.loadtxt(f"{d}/train_y.csv", delimiter=",", dtype=np.uint8))
    print(f"saved the parameters at {len(seen)} points; test accuracy at the end {G['acc'](seen[-1]):.2%}")

def windows(a):   # (n, h, w, f) -> (n, h/2, w/2, f, 4), as cnn_ref.pool
    n, h, w, f = a.shape
    return a.reshape(n, h // 2, 2, w // 2, 2, f).transpose(0, 1, 3, 5, 2, 4).reshape(n, h // 2, w // 2, f, 4)

def geometry(x):
    """The 3x3 patches of uint8 images, and which entries of each window have equal ones."""
    h, w = x.shape[1] - 2, x.shape[2] - 2
    P = np.stack([x[:, p:p + h, q:q + w] for p in range(3) for q in range(3)], -1)
    W = windows(P)[:, :, :, None]                         # (n, h/2, w/2, 1, 9, 4)
    eq = np.ones(W.shape[:4] + (4, 4), bool)
    for a, b in PAIRS:
        eq[..., a, b] = eq[..., b, a] = (W[..., a] == W[..., b]).all(-1)
    return P, eq

def exact(P, k, kb):
    """(c, u): c int64, c * u the exact convolution + bias."""
    ps = np.concatenate([k.ravel(), kb]).astype(np.float64)
    q = max([24 - int(e) for v, e in zip(ps, np.frexp(ps)[1]) if v], default=0)
    if 255 * np.abs(ps).sum() * 2.0 ** q >= 2.0 ** 63:
        raise OverflowError("parameters too far apart for int64")
    K, KB = ((a.astype(np.float64) * 2.0 ** q).astype(np.int64) for a in (k, kb))
    return P.astype(np.int64) @ K + 255 * KB, 1 / (255 * 2.0 ** q)

def windows_ok(c0, c1, eq):
    """UniformWindows on the segment from ReLU inputs c0 to c1 (affine in
    between, equal patches staying equal): all negative, four equal patches,
    or a w* that is positive and above every entry with another patch.  With
    c0 = c1: on some neighbourhood of the point, the image fixed."""
    ok = ((c0 < 0) & (c1 < 0)).all(-1) | eq.all((-1, -2))
    for s in range(4):
        above = (c0[..., s:s + 1] > c0) & (c1[..., s:s + 1] > c1)
        ok |= (c0[..., s] > 0) & (c1[..., s] > 0) & (above | eq[..., s]).all(-1)
    return ok

def tie_kinds(c, eq):
    """(ties above zero of equal patches, of different patches, windows with maximum 0 but not four equal patches)"""
    m = c.max(-1, keepdims=True)
    top = c == m
    differ = np.zeros(m.shape[:-1], bool)
    for a, b in PAIRS:
        differ |= top[..., a] & top[..., b] & ~eq[..., a, b]
    m, tied = m[..., 0], top.sum(-1) > 1
    return (m > 0) & tied & ~differ, (m > 0) & differ, (m == 0) & ~eq.all((-1, -2))

def top2(a):
    s = np.partition(a, -2, -1)
    return s[..., -1], s[..., -1] - s[..., -2]

def rows_of(z):
    m, gap = top2(z)
    return m < 0, gap == 0, gap

def measure(x, k, kb, w, wb):
    """Counts on one minibatch, its flags per image, and its near misses."""
    P, eq = geometry(x)
    c, u = exact(P, k, kb)
    c32 = conv(x[..., None].astype(np.float32) / np.float32(255), k.reshape(3, 3, 1, -1), kb)
    n = len(x)
    blank = ~P.any(-1)[..., None]
    v, v32 = windows(c), windows(c32)
    same, differ, mixed = tie_kinds(v, eq)
    same32, differ32, _ = tie_kinds(v32, eq)
    m, gap = top2(v)
    four_blank = windows(blank).all(-1)
    ok = windows_ok(v, v, eq)
    z = pool(np.maximum(c, 0) * u).reshape(n, -1) @ w.astype(np.float64) + wb
    neg, tied, zgap = rows_of(z)
    each = lambda a: a.reshape(n, -1)
    kink, bad = each(c == 0).any(1), each(~ok).any(1)
    counts = {
        "relu inputs": c.size, "zero": (c == 0).sum(), "zero, blank patch": ((c == 0) & blank).sum(),
        "zero, other patch": ((c == 0) & ~blank).sum(), "zero in float32, other patch": ((c32 == 0) & ~blank).sum(),
        "windows": m.size, "unique maximum > 0": ((m > 0) & ~same & ~differ).sum(), "all inputs < 0": (m < 0).sum(),
        "maximum input 0, equal patches": ((m == 0) & ~mixed).sum(), "maximum input 0, patches differ": mixed.sum(),
        "tied > 0, equal patches": same.sum(), "tied > 0, blank patches": (same & four_blank).sum(), "tied > 0, patches differ": differ.sum(),
        "tied > 0 in float32, patches differ": differ32.sum(), "tied > 0, but not in float32": (same & ~same32).sum(),
        "windows failing": (~ok).sum(),
        "rows": n, "largest logit < 0": neg.sum(), "largest logit tied": tied.sum(),
        "images: NoKink": (~kink).sum(), "images: windows": (~bad).sum(), "images: rows": (~neg & ~tied).sum(),
        "images: all, any -inf": (~kink & ~bad & ~tied).sum(), "images: all, -inf = 0": (~kink & ~bad & ~tied & ~neg).sum(),
        "batches": 1, "batches: NoKink": not kink.any(), "batches: windows": not bad.any(), "batches: rows": not (neg | tied).any(),
        "batches: all, any -inf": not (kink | bad | tied).any(), "batches: all, -inf = 0": not (kink | bad | tied | neg).any()}
    assert counts["windows failing"] == counts["maximum input 0, patches differ"] + counts["tied > 0, patches differ"]
    near = np.abs(c[c != 0]) * u, gap[(m > 0) & (gap > 0)] * u, zgap[zgap > 0]
    return counts, near, (c, u, c32, z)

def add(total, new):
    for n, a in new.items():
        total[n] = total.get(n, 0) + int(a)

def selftest():
    one = lambda *a: np.array(a, np.float32)
    def run(img, k, kb):
        k = np.array(k + [0] * (9 - len(k)), np.float32).reshape(9, 1)
        return measure(np.array(img, np.uint8).reshape(1, 4, 4), k, one(kb), np.ones((1, 2), np.float32) * one(1, -1), one(0, 0))[0]
    def expect(what, got, **want):
        for n, a in want.items():
            n = {"zero_": "zero", "blank": "zero, blank patch", "other": "zero, other patch", "other32": "zero in float32, other patch",
                 "unique": "unique maximum > 0", "dead": "all inputs < 0", "max0": "maximum input 0, equal patches",
                 "mixed": "maximum input 0, patches differ", "same": "tied > 0, equal patches", "empty": "tied > 0, blank patches", "differ": "tied > 0, patches differ",
                 "differ32": "tied > 0 in float32, patches differ", "fail": "windows failing", "tie": "largest logit tied"}[n]
            assert got[n] == a, (what, n, got[n], a)
    # 4x4 images, one window; the patches' first pixels are at 0, 1, 4, 5.
    zero = [0] * 16
    at = lambda **p: [p.get(f"p{i}", 0) for i in range(16)]
    expect("blank, bias 0", run(zero, [1], 0), zero_=4, blank=4, other=0, max0=1, mixed=0, fail=0, tie=1)
    expect("blank, bias < 0", run(zero, [1], -1), zero_=0, dead=1, fail=0, tie=1)
    expect("blank, bias > 0", run(zero, [1], 1), zero_=0, same=1, empty=1, differ=0, unique=0, fail=0, tie=0)
    expect("one bright pixel", run(at(p0=9), [1], 1), unique=1, same=0, zero_=0, fail=0)
    expect("two equal pixels, different patches", run(at(p0=9, p5=9), [1], 1), differ=1, differ32=1, same=0, fail=1)
    expect("tie by rounding", run(at(p0=255, p1=1, p5=255), [1, 2.0 ** -30], 0.5), differ=0, differ32=1, unique=1, fail=0)
    expect("one blank patch, bias 0", run([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9], [0] * 8 + [-1], 0),
           zero_=3, blank=3, other=0, mixed=1, max0=0, fail=1)
    expect("cancellation", run([9] * 16, [1, -1], 0), zero_=4, blank=0, other=4, other32=4, max0=1, fail=0)
    expect("zero by rounding", run([9] * 16, [2.0 ** -30, 1, -1], 0), zero_=0, other=0, other32=4, same=1, empty=0, fail=0)
    neg, tied, _ = rows_of(np.array([[-1., -2, -3], [1, 1, 0], [-1, -1, -5], [2, 1, 0]]))
    assert list(neg) == [1, 0, 1, 0] and list(tied) == [0, 1, 1, 0]
    # Segments: the maximum changes; it stays; an entry below it crosses 0; the maximum reaches 0; dead; equal patches.
    I = np.eye(4, dtype=bool)
    seg = lambda a, b, eq=I: bool(windows_ok(np.array(a), np.array(b), eq))
    assert [seg([2, 1, 0, 0], [1, 2, 0, 0]), seg([2, 1, 0, 0], [3, 1, 0, 0]), seg([2, 1, -1, 0], [2, 1, 1, 0]),
            seg([2, 1, -1, -1], [-1, -2, -1, -1]), seg([-1] * 4, [-2] * 4), seg([1] * 4, [-1] * 4, I | True)] == [0, 1, 1, 0, 1, 1]
    print("selftest: every counter gives the known count")

def load(out):
    R = np.load(f"{out}/replay.npz")
    R = {n: R[n] for n in R.files}
    return R, lambda i: tuple(R[n][i] for n in NAMES), np.load(f"{out}/train_x.npy"), np.load(f"{out}/train_y.npy")

def program(d):
    L = lambda f: np.loadtxt(f"{d}/{f}", delimiter=",", dtype=np.float32, ndmin=2)
    return L("cnn_k.csv"), L("cnn_kb.csv")[0], L("cnn_w.csv"), L("cnn_wb.csv")[0]

def validate(d, X):
    """The forward pass here against cnn_ref and the compiled program, and PLAN.md's earlier count."""
    k, kb, w, wb = p = program(d)
    xt = np.loadtxt(f"{d}/x.csv", delimiter=",", dtype=np.float32, max_rows=1000).reshape(-1, 28, 28)
    u8 = np.rint(xt * 255).astype(np.uint8)
    assert np.abs(u8 / 255 - xt).max() < 1e-4            # x.csv is rounded
    _, _, (c, u, c32, z) = measure(u8, *p)
    ref = logits(xt[..., None], k.reshape(3, 3, 1, F), kb, w.reshape(13, 13, F, M), wb)
    prog = np.loadtxt(f"{d}/cnn_logits.csv", delimiter=",", max_rows=1000)
    print(f"forward pass, 1000 test images, the program's parameters: max |diff| ReLU inputs vs cnn_ref {np.abs(c * u - c32).max():.1e}, "
          f"logits vs cnn_ref {np.abs(z - ref).max():.1e}, vs the program {np.abs(z - prog).max():.1e}")
    t = {}
    for i in range(0, 6000, BATCH):
        add(t, measure(X[i:i + BATCH], *p)[0])
    dead = t["all inputs < 0"] + t["maximum input 0, equal patches"] + t["maximum input 0, patches differ"]
    tied = t["tied > 0, equal patches"] + t["tied > 0, patches differ"]
    print(f"first 6000 training images, the program's parameters: {dead / t['windows']:.2%} of windows all zero, {tied / t['windows']:.2%} tied above zero")

def gradient(p, q, x, y):
    """The emitted gradient of k and kb, (p - q) / LR for consecutive steps, against one-sided difference quotients."""
    X, h = x[..., None].astype(np.float64) / 255, 1e-6
    p64 = [a.astype(np.float64) for a in p]
    def loss(k, kb):
        z = logits(X, k.reshape(3, 3, 1, F), kb, p64[2].reshape(13, 13, F, M), p64[3])
        m = z.max(1, keepdims=True)
        return (np.log(np.exp(z - m).sum(1)) + m[:, 0] - (z * y).sum(1)).mean()
    base = loss(*p64[:2])
    def side(i, s):
        a = np.zeros_like(p64[i]); g = a.copy()
        for j in np.ndindex(a.shape):
            a[j] = s * h; g[j] = (loss(*[b + a if i == n else b for n, b in enumerate(p64[:2])]) - base) / (s * h); a[j] = 0
        return g
    for i, n in enumerate(("k", "kb")):
        g, r, l = (p64[i] - q[i]) / LR, side(i, 1), side(i, -1)
        print(f"  gradient of {n}: max |emitted| {np.abs(g).max():.4f}; max |emitted - right| {np.abs(g - r).max():.1e}, "
              f"|emitted - left| {np.abs(g - l).max():.1e}, |right - left| {np.abs(r - l).max():.1e}")
        if n == "kb" and np.abs(r - l).max() > 1e-3:
            for m, a in (("emitted", g), ("right", r), ("left", l)):
                print(f"    {m:8}" + " ".join(f"{v:+.4f}" for v in a))

def quantiles(name, a):
    print(f"  {name}: min {a.min():.1e}, " + ", ".join(f"{(a < t).mean():.1e} below {t:g}" for t in (1e-6, 1e-5, 1e-4, 1e-3)))

def points(d, out, batches=60):
    selftest()
    R, at, X, Y = load(out)
    validate(d, X)
    last = len(R["k"]) - 1
    names = [0, 1, 10, 100, last // 2, last]
    table = []
    for i in names + ["program"]:
        p, t, near = program(d) if i == "program" else at(i), {}, []
        for rows in R["rows"][:batches]:
            c, n, _ = measure(X[rows], *p)
            add(t, c); near.append(n)
        table.append(t)
        print(f"after step {i}:" if i != "program" else "the program's final parameters:",
              f"biases exactly 0: {(p[1] == 0).sum()} of {F}")
        for name, a in zip(("nonzero |ReLU input|", "nonzero gap of a window's top two (maximum > 0)", "nonzero gap of a row's top two"), zip(*near)):
            quantiles(name, np.concatenate(a))
        if i != "program" and i < last:
            gradient(p, at(i + 1), X[R["rows"][i]], Y[R["rows"][i]])
    print(f"\n{'counts':38}" + "".join(f"{'step ' + str(i) if i != 'program' else i:>12}" for i in names + ["program"]))
    for n in table[0]:
        print(f"{n:38}" + "".join(f"{t[n]:12}" for t in table))

def steps(d, out, stride=10):
    selftest()
    R, at, X, _ = load(out)
    t, s, seen, last = {}, {}, {}, len(R["k"]) - 1
    for i in range(0, last, stride):
        x, p, q = X[R["rows"][i]], at(i), at(i + 1)
        counts, _, (c0, u0, _, z0) = measure(x, *p)
        _, _, (c1, u1, _, z1) = measure(x, *q)
        add(t, counts)
        for n in ("zero", "zero in float32, other patch", "windows failing", "tied > 0 in float32, patches differ", "largest logit < 0", "largest logit tied"):
            if counts[n]: seen.setdefault(n, []).append(i)
        kink = np.sign(c0) * np.sign(c1) <= 0
        bad = ~windows_ok(windows(c0), windows(c1), geometry(x)[1])
        row = z0.argmax(1) != z1.argmax(1)
        each = lambda a: a.reshape(len(x), -1).any(1)
        img = each(kink), each(bad), row
        add(s, {"ReLU inputs": kink.size, "ReLU inputs reaching 0": kink.sum(), "windows": bad.size, "windows failing": bad.sum(),
                "rows": len(x), "rows changing their largest logit (failures, at least)": row.sum(),
                "images: NoKink": (~img[0]).sum(), "images: windows": (~img[1]).sum(), "images: NoKink and windows": (~img[0] & ~img[1]).sum(),
                "steps": 1, "steps: NoKink": not img[0].any(), "steps: windows": not img[1].any()})
        s["fewest ReLU inputs reaching 0 in a step"] = min(s.get("fewest ReLU inputs reaching 0 in a step", kink.size), int(kink.sum()))
        s.setdefault("moves", []).append(np.median(np.abs(c1 * u1 - c0 * u0)))
    print(f"steps 0, {stride}, ... of {last}, each at its own parameters on its own minibatch:")
    for n, a in t.items(): print(f"  {n:38}{a:14}")
    for n, a in seen.items(): print(f"  steps with {n}: {len(a)}, the first {a[:8]}, the last {a[-1]}")
    moves = s.pop("moves")
    print("along the segment from each step's parameters to the next's, the minibatch fixed:")
    for n, a in s.items(): print(f"  {n:56}{a:14}")
    print(f"  median |change of a ReLU input| in a step: {np.median(moves):.1e} (over steps, {min(moves):.1e} to {max(moves):.1e})")

if __name__ == "__main__":
    mode, d, out = sys.argv[1:4]
    {"replay": replay, "points": points, "steps": steps}[mode](d, out, *map(int, sys.argv[4:]))
