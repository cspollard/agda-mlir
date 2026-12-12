# Inputs for Testing.Train.mnist (M6), written as CSV in DIR:
#   init_w1.csv … init_b2.csv  He-initialised parameters (seed 0; zero biases)
#   train_x.csv                the 60000 training images, raw pixels 0..255
#                              (the program scales them), in one fixed
#                              shuffled order (seed 1)
#   train_y.csv                one-hot labels in the same order
# and links x.csv, labels.txt to the test set in MNIST_DIR, for the
# inference program and test/mnist_check.py.
#
#   python3 test/mnist_train_data.py RAW_DIR MNIST_DIR DIR
import gzip, os, sys
import numpy as np

raw, mnist, out = sys.argv[1:]
os.makedirs(out, exist_ok=True)

def idx(name):
    with gzip.open(f"{raw}/{name}.gz") as f:
        data = f.read()
    ndim = data[3]
    dims = [int.from_bytes(data[4 + 4 * i: 8 + 4 * i], "big") for i in range(ndim)]
    return np.frombuffer(data, dtype=np.uint8, offset=4 + 4 * ndim).reshape(dims)

x = idx("train-images-idx3-ubyte").reshape(-1, 784)
y = idx("train-labels-idx1-ubyte").astype(np.int64)
perm = np.random.default_rng(1).permutation(len(x))
np.savetxt(f"{out}/train_x.csv", x[perm], fmt="%d", delimiter=",")
np.savetxt(f"{out}/train_y.csv", np.eye(10, dtype=np.int64)[y[perm]], fmt="%d", delimiter=",")

rng = np.random.default_rng(0)
w1 = (rng.standard_normal((784, 128)) * np.sqrt(2 / 784)).astype(np.float32)
w2 = (rng.standard_normal((128, 10)) * np.sqrt(2 / 128)).astype(np.float32)
for name, a in (("init_w1", w1), ("init_b1", np.zeros((1, 128), np.float32)),
                ("init_w2", w2), ("init_b2", np.zeros((1, 10), np.float32))):
    np.savetxt(f"{out}/{name}.csv", a, fmt="%.9g", delimiter=",")

for f in ("x.csv", "labels.txt"):
    dst = f"{out}/{f}"
    if not os.path.lexists(dst):
        os.symlink(os.path.abspath(f"{mnist}/{f}"), dst)
