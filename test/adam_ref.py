# Adam and AdamW in NumPy, as NN.Adam states them: the constants are
# ratios, and 1 - beta is (den - num) / den.
import numpy as np

class Adam:
    def __init__(self, params, lr, decay=None, b1=(9, 10), b2=(999, 1000), eps=(1, 100000000)):
        ty = params[0].dtype.type
        r = lambda q: ty(q[0]) / ty(q[1])
        co = lambda q: ty(q[1] - q[0]) / ty(q[1])
        self.lr, self.decay = r(lr), None if decay is None else r(decay)
        self.b1, self.c1, self.b2, self.c2, self.eps = r(b1), co(b1), r(b2), co(b2), r(eps)
        self.m = [np.zeros_like(p) for p in params]
        self.v = [np.zeros_like(p) for p in params]
        self.t1, self.t2 = ty(1), ty(1)

    def step(self, params, grads):
        """Update params (a list of arrays) in place."""
        self.t1, self.t2 = self.b1 * self.t1, self.b2 * self.t2
        one = type(self.t1)(1)
        for p, g, m, v in zip(params, grads, self.m, self.v):
            m[...] = self.b1 * m + self.c1 * g
            v[...] = self.b2 * v + self.c2 * (g * g)
            q = p if self.decay is None else p - (self.lr * self.decay) * p
            p[...] = q - (self.lr * (m / (one - self.t1))) / (np.sqrt(v / (one - self.t2)) + self.eps)
