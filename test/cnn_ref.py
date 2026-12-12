# NumPy reference for NN.CNN (imported by test/mnist_check.py and usable
# standalone on build/cnn): valid NHWC/HWCF convolution at stride 1, a
# per-channel bias, ReLU, 2x2 max-pool at stride 2, then a dense layer
# over the flattened (h, w, c) features.
import numpy as np

def conv(x, k, kb):
    kh, kw, _, f = k.shape
    n, h, w, _ = x.shape
    oh, ow = h - kh + 1, w - kw + 1
    out = np.zeros((n, oh, ow, f), x.dtype)
    for p in range(kh):
        for q in range(kw):
            out += np.einsum("nhwc,cf->nhwf", x[:, p:p + oh, q:q + ow, :], k[p, q])
    return out + kb

def pool(y):
    n, h, w, f = y.shape
    return y[:, :h // 2 * 2, :w // 2 * 2].reshape(n, h // 2, 2, w // 2, 2, f).max((2, 4))

def logits(x, k, kb, w, wb):
    p = pool(np.maximum(conv(x, k, kb), 0))
    return p.reshape(len(p), -1) @ w.reshape(-1, w.shape[-1]) + wb

if __name__ == "__main__":
    import sys
    d = sys.argv[1]
    L = lambda f: np.loadtxt(f"{d}/{f}", delimiter=",", ndmin=1)
    x = L("x.csv").reshape(2, 5, 7, 2)
    k, kb = L("cnn_k.csv").reshape(2, 2, 2, 3), L("cnn_kb.csv")
    w, wb = L("cnn_w.csv").reshape(2, 3, 3, 4), L("cnn_wb.csv")
    got = np.loadtxt(f"{d}/cnn_logits.csv", delimiter=",", ndmin=2)
    print("max |diff|", np.abs(logits(x, k, kb, w, wb) - got).max())
