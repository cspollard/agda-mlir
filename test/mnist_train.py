# MNIST for Testing.MLP (M5): train a 784 -> 128 -> 10 MLP in NumPy
# (ReLU, softmax cross-entropy, minibatch SGD), then write, as CSV in
# DIR, what the generated program reads: x.csv (the 10000 test images,
# pixels / 255), w1.csv, b1.csv, w2.csv, b2.csv; and labels.txt for
# scoring.  Parameters are printed with 9 significant digits, enough to
# round-trip f32 exactly.  Until M6 (AD) this is where weights come from.
#
#   python3 test/mnist_train.py RAW_DIR DIR
import gzip, sys
import numpy as np

raw, out = sys.argv[1], sys.argv[2]

def idx(name):
    with gzip.open(f"{raw}/{name}.gz") as f:
        data = f.read()
    ndim = data[3]
    dims = [int.from_bytes(data[4 + 4 * i: 8 + 4 * i], "big") for i in range(ndim)]
    return np.frombuffer(data, dtype=np.uint8, offset=4 + 4 * ndim).reshape(dims)

xtr = idx("train-images-idx3-ubyte").reshape(-1, 784).astype(np.float32) / 255
ytr = idx("train-labels-idx1-ubyte").astype(np.int64)
xte = idx("t10k-images-idx3-ubyte").reshape(-1, 784).astype(np.float32) / 255
yte = idx("t10k-labels-idx1-ubyte").astype(np.int64)

rng = np.random.default_rng(0)
w1 = (rng.standard_normal((784, 128)) * np.sqrt(2 / 784)).astype(np.float32)
b1 = np.zeros(128, np.float32)
w2 = (rng.standard_normal((128, 10)) * np.sqrt(2 / 128)).astype(np.float32)
b2 = np.zeros(10, np.float32)

lr, batch = 0.1, 64
for epoch in range(5):
    perm = rng.permutation(len(xtr))
    for i in range(0, len(xtr), batch):
        j = perm[i:i + batch]
        x, y = xtr[j], ytr[j]
        h = np.maximum(x @ w1 + b1, 0)
        z = h @ w2 + b2
        p = np.exp(z - z.max(1, keepdims=True)); p /= p.sum(1, keepdims=True)
        p[np.arange(len(y)), y] -= 1
        g = p / len(y)
        gh = (g @ w2.T) * (h > 0)
        w2 -= lr * h.T @ g; b2 -= lr * g.sum(0)
        w1 -= lr * x.T @ gh; b1 -= lr * gh.sum(0)
    acc = ((np.maximum(xte @ w1 + b1, 0) @ w2 + b2).argmax(1) == yte).mean()
    print(f"epoch {epoch + 1}: test accuracy {acc:.4f}")

def write(name, a, fmt):
    np.savetxt(f"{out}/{name}", np.atleast_2d(a), fmt=fmt, delimiter=",")

write("x.csv", xte, "%.6g")
write("w1.csv", w1, "%.9g")
write("b1.csv", b1, "%.9g")
write("w2.csv", w2, "%.9g")
write("b2.csv", b2, "%.9g")
np.savetxt(f"{out}/labels.txt", yte, fmt="%d")
