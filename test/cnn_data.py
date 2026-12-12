# Inputs for Testing.CNN.small: 2 images of 5x7x2 (NHWC), a 2x2x2x3
# kernel (HWCF) and its bias, dense weights 2x3x3x4 and bias, as CSV in
# DIR.  Small dyadic rationals (k/4 for x, k/8 for parameters), so the
# logits are exact in f32 and in the oracle's double precision.
import random, sys

d = sys.argv[1]
rng = random.Random(11)

def write(name, count, den):
    with open(f"{d}/{name}", "w") as f:
        f.write(",".join(str(rng.randint(-8, 8) / den) for _ in range(count)) + "\n")

write("x.csv", 2 * 5 * 7 * 2, 4)
write("cnn_k.csv", 2 * 2 * 2 * 3, 8)
write("cnn_kb.csv", 3, 8)
write("cnn_w.csv", 2 * 3 * 3 * 4, 8)
write("cnn_wb.csv", 4, 8)
