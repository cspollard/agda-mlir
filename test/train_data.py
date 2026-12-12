# Inputs for Testing.Train.small (f64): initial parameters (k/8) and
# nb·b training rows of pixel values 0..255 with one-hot targets, in DIR.
import random, sys

d = sys.argv[1]
b, n, h, m, nb = 2, 6, 5, 3, 3
rng = random.Random(11)

def write(name, rows, cols, gen):
    with open(f"{d}/{name}", "w") as f:
        for _ in range(rows):
            f.write(",".join(str(gen()) for _ in range(cols)) + "\n")

write("init_w1.csv", n, h, lambda: rng.randint(-8, 8) / 8)
write("init_b1.csv", 1, h, lambda: rng.randint(-8, 8) / 8)
write("init_w2.csv", h, m, lambda: rng.randint(-8, 8) / 8)
write("init_b2.csv", 1, m, lambda: rng.randint(-8, 8) / 8)
write("train_x.csv", nb * b, n, lambda: rng.randint(0, 255))
with open(f"{d}/train_y.csv", "w") as f:
    for _ in range(nb * b):
        c = rng.randrange(m)
        f.write(",".join("1" if j == c else "0" for j in range(m)) + "\n")
