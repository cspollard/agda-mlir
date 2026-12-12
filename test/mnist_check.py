# Compare the generated MNIST program's outputs with NumPy, computing
# the same MLP in float32 from the same CSV files the program read.
import sys, time
import numpy as np

d, start = sys.argv[1], float(sys.argv[2])
elapsed = time.time() - start
L = lambda f: np.loadtxt(f"{d}/{f}", delimiter=",", dtype=np.float32, ndmin=2)
x, w1, b1, w2, b2 = (L(f) for f in ("x.csv", "w1.csv", "b1.csv", "w2.csv", "b2.csv"))
labels = np.loadtxt(f"{d}/labels.txt", dtype=np.int64)
want = np.maximum(x @ w1 + b1, 0) @ w2 + b2
got, probs = L("logits.csv"), L("probs.csv")
err = np.abs(got - want).max()
agree = (got.argmax(1) == want.argmax(1)).mean()
acc = (probs.argmax(1) == labels).mean()
print(f"run (read 7.9M numbers, infer, write) {elapsed:.2f}s")
print(f"logits vs NumPy: max |diff| {err:.2e}; predictions agree on {agree:.2%}")
print(f"test accuracy {acc:.2%} on {len(labels)} images")
if err > 1e-3 or agree < 1:
    sys.exit(1)
