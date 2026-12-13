# Compare an executable's world with the reference handler's (as
# test/io_compare.py), but exactly: a file build/rng/<name>-<type>.csv
# holds values of <type>; integers must be equal, f32 values equal as
# f32 (the runtime prints them with %.9g, which round-trips), f64
# values equal as f64 (%.17g).  Everything else is compared as text
# tokens.  Exception: normal*-f32/f64 files (Box–Muller: ln, sqrt, cos
# and sin are not correctly rounded, and the oracle computes f32 in
# double) agree within an absolute tolerance, 2e-6 at f32 and 1e-13 at
# f64 (|z| < 9); the largest deviation is reported.
import re, sys
import numpy as np

expected_path, out_path, err_path, code = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])

sections, current = {}, None
for line in open(expected_path).read().split("\n"):
    m = re.match(r"^== (stdout|stderr|file (.*)|exit (.*))$", line)
    if m:
        if m.group(3) is not None:
            sections["exit"] = m.group(3)
            current = None
        else:
            current = m.group(1)
            sections[current] = []
    elif current is not None:
        sections[current].append(line)

def tokens(s):
    return [t for t in re.split(r"[,\s]+", s) if t]

TOL = {"f32": 2e-6, "f64": 1e-13}
worst = {"f32": 0.0, "f64": 0.0}

def same(ty, a, b, approx=False):
    if approx:
        d = abs(float(a) - float(b))
        worst[ty] = max(worst[ty], d)
        return d <= TOL[ty]
    if ty in ("i32", "i64"):
        return int(a) == int(b)
    if ty == "f32":
        return np.float32(float(a)) == np.float32(float(b))
    if ty == "f64":
        return float(a) == float(b)
    return a == b

fails, values = 0, 0
approxN = 0
def check(name, ty, want, got, approx=False):
    global fails, values, approxN
    tw, tg = tokens(want), tokens(got)
    if approx:
        approxN += len(tw)
    elif ty is not None:
        values += len(tw)
    bad = [i for i, (a, b) in enumerate(zip(tw, tg)) if not same(ty, a, b, approx)]
    if len(tw) != len(tg) or bad:
        fails += 1
        i = bad[0] if bad else min(len(tw), len(tg))
        print(f"FAIL {name} ({ty}): {len(bad)} of {len(tw)} differ; first at {i}: "
              f"expected {tw[i] if i < len(tw) else '<end>'}, got {tg[i] if i < len(tg) else '<end>'}")

check("stdout", None, "\n".join(sections["stdout"]), open(out_path).read())
check("stderr", None, "\n".join(sections["stderr"]), open(err_path).read())
files = [k for k in sections if k.startswith("file ")]
for k in files:
    path = k[len("file "):]
    m = re.search(r"-(i32|i64|f32|f64)\.csv$", path)
    try:
        got = open(path).read()
    except OSError as e:
        got = f"<missing: {e}>"
    ty = m.group(1) if m else None
    check(k, ty, "\n".join(sections[k]), got, ty in TOL and path.split("/")[-1].startswith("normal"))
want_code = sections.get("exit")
if want_code == "stuck" or want_code is None or int(want_code) % 256 != code:
    fails += 1
    print(f"FAIL exit: expected {want_code} (mod 256), got {code}")
if fails:
    sys.exit(1)
msg = f"ok: {values} values in {len(files)} files agree bit for bit with the reference handler"
if approxN:
    msg += (f"; {approxN} normal samples within tolerance"
            f" (max |diff| f32 {worst['f32']:.2e}, f64 {worst['f64']:.2e})")
print(msg)
