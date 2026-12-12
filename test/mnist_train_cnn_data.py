# Inputs for Testing.TrainCNN.mnist (M6), written as CSV in DIR:
#   init_k.csv, init_kb.csv, init_w.csv, init_wb.csv
#                       He-initialised parameters (seed 0; zero biases):
#                       the 3x3x1x8 kernel as 9 rows (p, q, c) of 8
#                       filters, the dense weights as 1352 rows (h, w,
#                       c) of 10 classes
#   train_x.csv, train_y.csv, x.csv, labels.txt
#                       links to the files test/mnist_train_data.py wrote
#                       for the MLP (shuffled raw training pixels, one-hot
#                       labels, the test set), so nothing is stored twice
#
#   python3 test/mnist_train_cnn_data.py MLP_DIR DIR
import os, sys
import numpy as np

src, out = sys.argv[1:]
os.makedirs(out, exist_ok=True)
F, M = 8, 10
rng = np.random.default_rng(0)
k = (rng.standard_normal((9, F)) * np.sqrt(2 / 9)).astype(np.float32)
w = (rng.standard_normal((13 * 13 * F, M)) * np.sqrt(2 / (13 * 13 * F))).astype(np.float32)
for name, a in (("init_k", k), ("init_kb", np.zeros((1, F), np.float32)),
                ("init_w", w), ("init_wb", np.zeros((1, M), np.float32))):
    np.savetxt(f"{out}/{name}.csv", a, fmt="%.9g", delimiter=",")
for f in ("train_x.csv", "train_y.csv", "x.csv", "labels.txt"):
    dst = f"{out}/{f}"
    if not os.path.lexists(dst):
        os.symlink(os.path.abspath(f"{src}/{f}"), dst)
