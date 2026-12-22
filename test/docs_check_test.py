#!/usr/bin/env python3
"""test/docs_check.py rejects each kind of error it is there to find."""

import pathlib
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sys.dont_write_bytecode = True
from docs_check import check  # noqa: E402

GOOD = """# Title

## A heading: with `code`

[self](#a-heading-with-code) [file](other.md#other) `A.B` `B.C`
`A.B.Thing` `A.D` `Net.Tree` `src/A/B.agda` `make one` `make t*` [web](https://example.org/x)
`[not](a-link)`

```
make one VAR=1   # make nothing
[not](a-link)
```
"""

# (text appended to README.md, part of the message expected)
BAD = [
    ("[x](missing.md)", "broken link missing.md"),
    ("[x](#no-such)", "no heading for #no-such"),
    ("[x](other.md#no-such)", "no heading for other.md#no-such"),
    ("[a link\nover two lines](gone.md)", "broken link gone.md"),
    ("`A.Gone`", "no such module `A.Gone`"),
    ("`A.B.Gone`", "no such module `A.B.Gone`"),
    ("`src/A/Gone.agda`", "no such path"),
    ("`make gone`", "no such make target 'gone'"),
    ("```\nmake one gone\n```", "no such make target 'gone'"),
    ("`make z*`", "no such make target 'z*'"),
]


def run(extra, makefile=".PHONY: one two\none:\ntwo:\n", plan=""):
    with tempfile.TemporaryDirectory() as d:
        root = pathlib.Path(d)
        (root / "src/A").mkdir(parents=True)
        (root / "src/A/B.agda").write_text("record Thing : Set\n-- Gone\n")
        (root / "src/A/D").mkdir()
        (root / "src/A/D/E.agda").write_text(
            "module Net where\n  module Tree where\n")
        (root / "src/B").mkdir()
        (root / "src/B/C.agda").write_text("")
        (root / "Makefile").write_text(makefile)
        (root / "other.md").write_text("# Other\n")
        (root / "README.md").write_text(GOOD + "`make two`\n" + extra + "\n")
        # Only the work log of PLAN.md may name what no longer exists.
        (root / "PLAN.md").write_text(
            "## 5. Status\n\n**2026-01-01:** `A.Old`\n\n`A.B`\n" + plan)
        return check(root, ["README.md", "other.md"],
                     ["README.md", "PLAN.md"])


failures = []
if run(""):
    failures.append(f"the good tree is rejected: {run('')}")
for extra, expected in BAD:
    if not any(expected in e for e in run(extra)):
        failures.append(f"{extra!r} was not reported as {expected!r}")
unlisted = run("", ".PHONY: one two three\none:\ntwo:\nthree:\n")
if not any("'three' is not listed" in e for e in unlisted):
    failures.append("an unlisted .PHONY target was not reported")

if not any("`A.Table`" in e for e in run("", plan="\n| `A.Table` |\n")):
    failures.append("a stale name outside the work log was not reported")

for f in failures:
    print("FAIL:", f)
if failures:
    sys.exit(1)
print(f"ok: {len(BAD) + 3} document checks")
