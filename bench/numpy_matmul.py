# NumPy reference for test/bench.sh: the same inputs as Testing.Bench,
# the same checked entries, and seconds per matmul (best of 5 runs of
# `reps` calls).  Threads are set by OPENBLAS_NUM_THREADS.
import sys, time
import numpy as np

n, reps = int(sys.argv[1]), int(sys.argv[2])
i = np.arange(n)
A = ((7 * i[:, None] + 3 * i[None, :] + 1) % 11).astype(np.float32)
B = ((5 * i[:, None] + 2 * i[None, :] + 1) % 13).astype(np.float32)
C = A @ B
best = float("inf")
for _ in range(5):
    t0 = time.perf_counter()
    for _ in range(reps):
        A @ B
    best = min(best, (time.perf_counter() - t0) / reps)
print(best)
for (r, c) in [(0, 0), (n - 1, n - 1), (n // 2, n // 3)]:
    print(f"{C[r, c]:.9g}")
