# MNIST for Testing.CNN (M5): train NN.CNN's network in NumPy -- 3x3
# conv, 8 filters, + bias, ReLU, 2x2 max-pool, dense 13*13*8 -> 10 --
# with softmax cross-entropy and minibatch SGD (backprop by hand,
# im2col per minibatch), then write its parameters as CSV in DIR:
# cnn_k.csv (3x3x1x8, HWCF), cnn_kb.csv, cnn_w.csv (13x13x8x10, i.e.
# the flattened (h, w, c) x 10 matrix), cnn_wb.csv.  x.csv and
# labels.txt come from test/mnist_train.py.
#
#   python3 test/mnist_train_cnn.py RAW_DIR DIR
import gzip, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cnn_ref import logits

raw, out = sys.argv[1], sys.argv[2]

def idx(name):
    with gzip.open(f"{raw}/{name}.gz") as f:
        data = f.read()
    ndim = data[3]
    dims = [int.from_bytes(data[4 + 4 * i: 8 + 4 * i], "big") for i in range(ndim)]
    return np.frombuffer(data, dtype=np.uint8, offset=4 + 4 * ndim).reshape(dims)

xtr = idx("train-images-idx3-ubyte").astype(np.float32) / 255
ytr = idx("train-labels-idx1-ubyte").astype(np.int64)
xte = idx("t10k-images-idx3-ubyte").astype(np.float32)[..., None] / 255
yte = idx("t10k-labels-idx1-ubyte").astype(np.int64)

F, M = 8, 10
rng = np.random.default_rng(0)
k = (rng.standard_normal((9, F)) * np.sqrt(2 / 9)).astype(np.float32)
kb = np.zeros(F, np.float32)
w = (rng.standard_normal((13 * 13 * F, M)) * np.sqrt(2 / (13 * 13 * F))).astype(np.float32)
wb = np.zeros(M, np.float32)

def patches(x):  # (B, 28, 28) -> (B, 26, 26, 9)
    return np.stack([x[:, p:p + 26, q:q + 26] for p in range(3) for q in range(3)], -1)

def accuracy():
    z = np.concatenate([logits(xte[i:i + 1000], k.reshape(3, 3, 1, F), kb, w.reshape(13, 13, F, M), wb)
                        for i in range(0, len(xte), 1000)])
    return (z.argmax(1) == yte).mean()

lr, batch = 0.05, 64
for epoch in range(3):
    perm = rng.permutation(len(xtr))
    for i in range(0, len(xtr), batch):
        j = perm[i:i + batch]
        x, y, B = xtr[j], ytr[j], len(j)
        P = patches(x)
        c = P @ k + kb                                  # (B, 26, 26, F)
        r = np.maximum(c, 0)
        r6 = r.reshape(B, 13, 2, 13, 2, F)
        p = r6.max((2, 4))                              # (B, 13, 13, F)
        z = p.reshape(B, -1) @ w + wb
        g = np.exp(z - z.max(1, keepdims=True)); g /= g.sum(1, keepdims=True)
        g[np.arange(B), y] -= 1; g /= B
        gp = (g @ w.T).reshape(B, 13, 13, F)
        mask = r6 == p[:, :, None, :, None, :]
        mask = mask / mask.sum((2, 4), keepdims=True)   # split ties
        gc = (mask * gp[:, :, None, :, None, :]).reshape(B, 26, 26, F) * (c > 0)
        w -= lr * p.reshape(B, -1).T @ g; wb -= lr * g.sum(0)
        k -= lr * P.reshape(-1, 9).T @ gc.reshape(-1, F); kb -= lr * gc.sum((0, 1, 2))
    print(f"epoch {epoch + 1}: test accuracy {accuracy():.4f}")

def write(name, a):
    np.savetxt(f"{out}/{name}", np.atleast_2d(a.reshape(-1, a.shape[-1])), fmt="%.9g", delimiter=",")

write("cnn_k.csv", k)        # rows (p, q, c), columns f: HWCF row-major
write("cnn_kb.csv", kb)
write("cnn_w.csv", w)        # rows (h, w, c), columns k
write("cnn_wb.csv", wb)
