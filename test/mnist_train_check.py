# Replay Testing.Train.mnist in NumPy (float32): the same initial
# parameters (He initialisation from seed 0, replayed by
# test/rng_replay.py and checked against the program's init_*.csv to
# 1e-6: Box-Muller's log and cos are libm's in the program, NumPy's
# here), batches in the same order (each epoch e shuffled by the Feistel
# permutation of NN.Random with key foldIn e (foldIn 2 (key SHUFFLE)),
# replayed exactly: batch j is rows perm[j*BATCH:(j+1)*BATCH]), the same
# loss and learning rate;
# compare its parameters with the program's, and report both test
# accuracies.  SGD amplifies rounding differences a little over
# 3000 steps, so the comparison is loose: the parameters must agree to
# 0.25 (measured 4.2e-2; replaying the batches in another order gives
# 0.67), and the test accuracy must exceed 97%.
#
#   python3 test/mnist_train_check.py DIR EPOCHS BATCH LR SHUFFLE TIMEFILE
import os, re, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rng_replay import he, split, permutation, foldin

d, epochs, batch, lr, shuffle, timefile = (sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), np.float32(sys.argv[4]),
                                           int(sys.argv[5]), sys.argv[6])
L = lambda f: np.loadtxt(f"{d}/{f}", delimiter=",", dtype=np.float32, ndmin=2)
x = L("train_x.csv") / np.float32(255)
y = L("train_y.csv")
k1, k2 = split(0)
w1, w2 = he(np.float32, k1, (784, 128), 784), he(np.float32, k2, (128, 10), 128)
b1, b2 = np.zeros((1, 128), np.float32), np.zeros((1, 10), np.float32)
init = max(np.abs(L(f"init_{n}.csv") - a).max() for n, a in (("w1", w1), ("b1", b1), ("w2", w2), ("b2", b2)))
print(f"init: He initialisation vs NumPy replay: max |diff| {init:.2e}")
if init > 1e-6:
    sys.exit(1)
nb = len(x) // batch
ks = foldin(shuffle, 2)
for e in range(epochs):
    perm = permutation(foldin(ks, e), nb, batch)
    for i in range(nb):
        rows = perm[i * batch:(i + 1) * batch]
        xb, yb = x[rows], y[rows]
        a = xb @ w1 + b1; h = np.maximum(a, 0)
        z = h @ w2 + b2
        p = np.exp(z - z.max(1, keepdims=True)); p /= p.sum(1, keepdims=True)
        g = (p - yb) / np.float32(batch)
        gw2, gb2 = h.T @ g, g.sum(0, keepdims=True)
        gh = (g @ w2.T) * (a > 0)
        gw1, gb1 = xb.T @ gh, gh.sum(0, keepdims=True)
        w1 -= lr * gw1; b1 -= lr * gb1; w2 -= lr * gw2; b2 -= lr * gb2

xt = L("x.csv"); labels = np.loadtxt(f"{d}/labels.txt", dtype=np.int64)
acc = lambda p: ((np.maximum(xt @ p[0] + p[1], 0) @ p[2] + p[3]).argmax(1) == labels).mean()
prog = [L(f"{n}.csv") for n in ("w1", "b1", "w2", "b2")]
diff = max(np.abs(a - b).max() for a, b in zip(prog, (w1, b1, w2, b2)))
t = open(timefile).read()
secs = float(re.search(r"([\d.]+) real", t).group(1))
mb = int(re.search(r"(\d+)\s+maximum resident", t).group(1)) / 2**20
print(f"train: {epochs} epochs in {secs:.1f}s, peak {mb:.0f} MB; parameters vs NumPy replay: "
      f"max |diff| {diff:.2e}; test accuracy {acc(prog):.2%} (NumPy replay {acc((w1, b1, w2, b2)):.2%})")
if acc(prog) < 0.97 or diff > 0.25:
    sys.exit(1)
