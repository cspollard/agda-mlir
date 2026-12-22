# Replay Testing.TrainCNN.mnist in NumPy (float32): the same initial
# parameters (He initialisation from seed 0, replayed by
# test/rng_replay.py and checked against the program's init_*.csv to
# 1e-6), batches in the same order (each epoch shuffled by the Feistel
# permutation with key foldIn e (foldIn 2 (key SHUFFLE)), replayed
# exactly, as in test/mnist_train_check.py), the same loss and learning
# rate; compare its parameters with the program's, and report both test
# accuracies.  The gradient follows the program's choices at ties: the
# maximisers of a max-pool window share its cotangent equally, and
# ReLU passes it where x >= 0.  Rounding differences are amplified by
# SGD over thousands of steps, so the comparison of parameters is loose
# (they must agree to PARAM_TOL, see below), and test accuracy >= 97%.
#
#   python3 test/mnist_train_cnn_check.py DIR EPOCHS BATCH K D SHUFFLE TIMEFILE
import os, re, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cnn_ref import logits
from rng_replay import he, split, permutation, foldin

d, epochs, batch = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
lr = np.float32(int(sys.argv[4])) / np.float32(int(sys.argv[5]))
shuffle, timefile = int(sys.argv[6]), sys.argv[7]
L = lambda f: np.loadtxt(f"{d}/{f}", delimiter=",", dtype=np.float32, ndmin=2)
F, M = 8, 10
PARAM_TOL = 0.2   # measured 1.9e-2; another batch order gives 0.55

def patches(x):  # (B, 28, 28) -> (B, 26, 26, 9)
    return np.stack([x[:, p:p + 26, q:q + 26] for p in range(3) for q in range(3)], -1)

k1, k2 = split(0)
init = (he(np.float32, k1, (9, F), 9), np.zeros(F, np.float32),
        he(np.float32, k2, (13 * 13 * F, M), 13 * 13 * F), np.zeros(M, np.float32))
if len(sys.argv) <= 8:
    dev = max(np.abs(L(f"init_{n}.csv").reshape(a.shape) - a).max() for n, a in zip(("k", "kb", "w", "wb"), init))
    print(f"init: He initialisation vs NumPy replay: max |diff| {dev:.2e}")
    if not (dev <= 1e-6):
        sys.exit(1)

def replay():
    x = np.loadtxt(f"{d}/train_x.csv", delimiter=",", dtype=np.float32).reshape(-1, 28, 28) / np.float32(255)
    y = L("train_y.csv")
    k, kb, w, wb = init
    nb = len(x) // batch
    ks = foldin(shuffle, 2)
    for e in range(epochs):
        perm = permutation(foldin(ks, e), nb, batch)
        for i in range(nb):
            rows = perm[i * batch:(i + 1) * batch]
            xb, yb = x[rows], y[rows]
            B = len(xb)
            P = patches(xb)
            c = P @ k + kb                                     # (B, 26, 26, F)
            r = np.maximum(c, 0)
            r6 = r.reshape(B, 13, 2, 13, 2, F)
            p = r6.max((2, 4))                                 # (B, 13, 13, F)
            z = p.reshape(B, -1) @ w + wb
            g = np.exp(z - z.max(1, keepdims=True)); g /= g.sum(1, keepdims=True)
            g = (g - yb) / np.float32(B)
            gp = (g @ w.T).reshape(B, 13, 13, F)
            mask = (r6 == p[:, :, None, :, None, :]).astype(np.float32)
            mask /= mask.sum((2, 4), keepdims=True)            # ties share equally
            gc = (mask * gp[:, :, None, :, None, :]).reshape(B, 26, 26, F) * (c >= 0)
            gw, gwb = p.reshape(B, -1).T @ g, g.sum(0)
            gk, gkb = P.reshape(-1, 9).T @ gc.reshape(-1, F), gc.sum((0, 1, 2))
            k -= lr * gk; kb -= lr * gkb; w -= lr * gw; wb -= lr * gwb
    return k, kb, w, wb

xt = L("x.csv").reshape(-1, 28, 28, 1); labels = np.loadtxt(f"{d}/labels.txt", dtype=np.int64)
def acc(p):
    k, kb, w, wb = p
    z = np.concatenate([logits(xt[i:i + 1000], k.reshape(3, 3, 1, F), kb, w.reshape(13, 13, F, M), wb)
                        for i in range(0, len(xt), 1000)])
    return (z.argmax(1) == labels).mean()

want = replay()
if len(sys.argv) > 8:   # tuning: no program output to compare
    print(f"NumPy replay: test accuracy {acc(want):.2%}"); sys.exit(0)
prog = (L("cnn_k.csv"), L("cnn_kb.csv")[0], L("cnn_w.csv"), L("cnn_wb.csv")[0])
diff = max(np.abs(a - b).max() for a, b in zip(prog, want))
t = open(timefile).read()
secs = float(re.search(r"([\d.]+) real", t).group(1))
mb = int(re.search(r"(\d+)\s+maximum resident", t).group(1)) / 2**20
print(f"train: {epochs} epochs in {secs:.1f}s, peak {mb:.0f} MB; parameters vs NumPy replay: "
      f"max |diff| {diff:.2e}; test accuracy {acc(prog):.2%} (NumPy replay {acc(want):.2%})")
if not (acc(prog) >= 0.97 and diff <= PARAM_TOL):
    sys.exit(1)
