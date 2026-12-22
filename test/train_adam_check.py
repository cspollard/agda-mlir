# Replay Testing.Train.smallAdam / smallAdamW in NumPy (float64): the
# inputs test/train_data.py wrote in DIR, batches shuffled as NN.Loop
# does (test/rng_replay.py), and Adam as test/adam_ref.py states it.
# The program's trained parameters must agree to 1e-9 (both are f64;
# only the order of sums in the matrix products differs).
#
#   python3 test/train_adam_check.py DIR LR DECAY     (DECAY 0: Adam)
import os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rng_replay import permutation, foldin
from adam_ref import Adam

d = sys.argv[1]
ratio = lambda s: (round(float(s) * 1000), 1000)
lr, decay = ratio(sys.argv[2]), None if float(sys.argv[3]) == 0 else ratio(sys.argv[3])
BATCH, NB, EPOCHS, SHUFFLE = 2, 3, 2, 5
L = lambda f: np.loadtxt(f"{d}/{f}", delimiter=",", dtype=np.float64, ndmin=2)
x, y = L("train_x.csv") / 255.0, L("train_y.csv")
params = [L(f"init_{n}.csv") for n in ("w1", "b1", "w2", "b2")]
w1, b1, w2, b2 = params
opt = Adam(params, lr, decay)
ks = foldin(SHUFFLE, 2)
for e in range(EPOCHS):
    perm = permutation(foldin(ks, e), NB, BATCH)
    for i in range(NB):
        rows = perm[i * BATCH:(i + 1) * BATCH]
        xb, yb = x[rows], y[rows]
        a = xb @ w1 + b1; h = np.maximum(a, 0)
        z = h @ w2 + b2
        p = np.exp(z - z.max(1, keepdims=True)); p /= p.sum(1, keepdims=True)
        g = (p - yb) / BATCH
        gh = (g @ w2.T) * (a > 0)
        opt.step(params, [xb.T @ gh, gh.sum(0, keepdims=True), h.T @ g, g.sum(0, keepdims=True)])
prog = [L(f"{n}.csv") for n in ("w1", "b1", "w2", "b2")]
diff = max(np.abs(a - b).max() for a, b in zip(prog, params))
print(f"{os.path.basename(d)}: parameters vs NumPy replay: max |diff| {diff:.2e}")
if not (diff <= 1e-9):
    sys.exit(1)
