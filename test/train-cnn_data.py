# Inputs for Testing.TrainCNN.small (f64): initial parameters (k/8) and
# nb·b training images of 5x5 pixel values 0..255 with one-hot targets,
# in DIR.
import random, sys

d = sys.argv[1]
b, h, c, f, kh, ph, m, nb = 2, 5, 1, 2, 2, 2, 3, 2
rng = random.Random(11)

def write(name, rows, cols, gen):
    with open(f"{d}/{name}", "w") as fh:
        for _ in range(rows):
            fh.write(",".join(str(gen()) for _ in range(cols)) + "\n")

write("init_k.csv", kh * kh * c, f, lambda: rng.randint(-8, 8) / 8)
write("init_kb.csv", 1, f, lambda: rng.randint(-8, 8) / 8)
write("init_w.csv", ph * ph * f, m, lambda: rng.randint(-8, 8) / 8)
write("init_wb.csv", 1, m, lambda: rng.randint(-8, 8) / 8)
write("train_x.csv", nb * b, h * h * c, lambda: rng.randint(0, 255))
with open(f"{d}/train_y.csv", "w") as fh:
    for _ in range(nb * b):
        k = rng.randrange(m)
        fh.write(",".join("1" if j == k else "0" for j in range(m)) + "\n")
