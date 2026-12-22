# Compare a generated MNIST program's logits with NumPy, computing the
# same network in float32 from the same CSV files the program read, and
# check its predictions (its own argmax, NN.Argmax) against NumPy's;
# report its accuracy, run time and peak memory.
#
#   python3 test/mnist_check.py mlp|cnn DIR TIMEFILE
import os, re, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cnn_ref

net, d, timefile = sys.argv[1:]
L = lambda f: np.loadtxt(f"{d}/{f}", delimiter=",", dtype=np.float32, ndmin=2)
x = L("x.csv")
labels = np.loadtxt(f"{d}/labels.txt", dtype=np.int64)
if net == "mlp":
    w1, b1, w2, b2 = (L(f) for f in ("w1.csv", "b1.csv", "w2.csv", "b2.csv"))
    want = np.maximum(x @ w1 + b1, 0) @ w2 + b2
    got, pred = L("logits.csv"), L("pred.csv")
else:
    k = L("cnn_k.csv").reshape(3, 3, 1, -1)
    kb = L("cnn_kb.csv")[0]
    w = L("cnn_w.csv").reshape(13, 13, k.shape[-1], -1)
    wb = L("cnn_wb.csv")[0]
    imgs = x.reshape(-1, 28, 28, 1)
    want = np.concatenate([cnn_ref.logits(imgs[i:i + 1000], k, kb, w, wb)
                           for i in range(0, len(imgs), 1000)])
    got, pred = L("cnn_logits.csv"), L("cnn_pred.csv")
t = open(timefile).read()
secs = float(re.search(r"([\d.]+) real", t).group(1))
mb = int(re.search(r"(\d+)\s+maximum resident", t).group(1)) / 2**20
err = np.abs(got - want).max()
pred = pred.reshape(-1).astype(np.int64)   # the program's own argmax
agree = (pred == want.argmax(1)).mean()
acc = (pred == labels).mean()
print(f"{net}: run {secs:.2f}s, peak {mb:.0f} MB; logits vs NumPy: max |diff| {err:.2e}, "
      f"predictions agree on {agree:.2%}; test accuracy {acc:.2%}")
if not (err <= 1e-3) or agree < 1:
    sys.exit(1)
