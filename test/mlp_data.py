# Inputs for Testing.MLP.small: a batch x and two layers' weights and
# biases, as CSV in DIR.  Entries are small dyadic rationals (k/4 for
# x, k/8 for parameters), so every product and sum in the logits is
# exact in f32 and in the oracle's double precision.
import random, sys

d = sys.argv[1]
b, n, h, m = 3, 6, 5, 4
rng = random.Random(7)

def write(name, rows, cols, den):
    with open(f"{d}/{name}", "w") as f:
        for _ in range(rows):
            f.write(",".join(str(rng.randint(-8, 8) / den) for _ in range(cols)) + "\n")

write("x.csv", b, n, 4)
write("w1.csv", n, h, 8)
write("b1.csv", 1, h, 8)
write("w2.csv", h, m, 8)
write("b2.csv", 1, m, 8)
