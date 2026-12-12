# Compare an executable's observable world with the reference handler's
# (Testing.IO.expected): stdout, stderr, each file, and the exit code
# (mod 256, as the shell sees it).  Contents are compared token by
# token (tokens split at whitespace and commas, which both programs
# print identically); numeric tokens to a relative tolerance (floats
# are computed in double precision by the oracle), others exactly.
import re, sys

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

def text(k):
    return "\n".join(sections[k])

def tokens(s):
    return [t for t in re.split(r"([,\s])", s) if t and not t.isspace()]

def same(a, b):
    if a == b:
        return True
    try:
        x, y = float(a), float(b)
    except ValueError:
        return False
    return abs(x - y) <= 1e-6 * max(abs(x), abs(y)) + 1e-30

fails = 0
def check(name, want, got):
    global fails
    tw, tg = tokens(want), tokens(got)
    if len(tw) != len(tg) or not all(same(a, b) for a, b in zip(tw, tg)):
        fails += 1
        print(f"FAIL {name}:\n--- expected\n{want}\n--- got\n{got}")

check("stdout", text("stdout"), open(out_path).read())
check("stderr", text("stderr"), open(err_path).read())
files = [k for k in sections if k.startswith("file ")]
for k in files:
    path = k[len("file "):]
    try:
        got = open(path).read()
    except OSError as e:
        got = f"<missing: {e}>"
    check(k, text(k), got)
want_code = sections.get("exit")
if want_code == "stuck" or want_code is None or int(want_code) % 256 != code:
    fails += 1
    print(f"FAIL exit: expected {want_code} (mod 256), got {code}")
if fails:
    sys.exit(1)
print(f"ok: stdout, stderr, {len(files)} files and exit code {code} agree with the reference handler")
