#!/usr/bin/env python3
"""Check the agda-reals upstream ledger (UPSTREAM.md) against src/Upstream.

  1. src/Upstream imports only the standard library, agda-reals and
     src/Upstream itself (so each module can move as it is).
  2. Every top-level name defined in src/Upstream is a row of the
     "Staged" table of UPSTREAM.md, with the right staging module.
  3. Every row of that table names a definition of its staging module,
     and a target module that exists in lib/agda-reals.
  4. No staged name is already defined in its agda-reals target: if
     one is, agda-reals has gained it (e.g. after a submodule bump) and
     the local copy should go (move the row to "Already in agda-reals").

Usage: test/upstream.py   (from the repository root; exit 1 on failure)
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
STAGE = SRC / "Upstream"
REALS = ROOT / "lib" / "agda-reals" / "src"
LEDGER = ROOT / "UPSTREAM.md"

ALLOWED = ("Data.", "Algebra.", "Relation.", "Function.", "Level", "Upstream.")
KEYWORDS = {"open", "import", "module", "private", "infix", "infixl", "infixr",
            "data", "record", "field", "where", "postulate", "variable"}

errors = []


def module_name(path):
    return ".".join(path.relative_to(SRC).with_suffix("").parts)


def toplevel_names(path):
    """Names given a type signature at column 0."""
    names = set()
    for line in path.read_text().splitlines():
        m = re.match(r"^([^\s\-{(][^\s]*)\s+:", line)
        if m and m.group(1) not in KEYWORDS:
            names.add(m.group(1))
    return names


# 1. Imports.
staged = {}
for path in sorted(STAGE.rglob("*.agda")):
    mod = module_name(path)
    staged[mod] = toplevel_names(path)
    for line in path.read_text().splitlines():
        m = re.match(r"^\s*(?:open\s+)?import\s+(\S+)", line)
        if m and not m.group(1).startswith(ALLOWED):
            errors.append(f"{mod} imports {m.group(1)} (only stdlib, agda-reals, Upstream)")

# The Staged table: | `name` | `Upstream.X` | `Data.Real.Abstract.Y` | ... |
ledger = LEDGER.read_text()
section = re.search(r"^## Staged\b(.*?)(?=^## )", ledger, re.S | re.M)
if not section:
    sys.exit("UPSTREAM.md: no '## Staged' section")
rows = []
for line in section.group(1).splitlines():
    cells = [c.strip() for c in line.strip().strip("|").split("|")]
    if len(cells) >= 3 and all(c.startswith("`") for c in cells[:3]):
        rows.append(tuple(c.strip("`") for c in cells[:3]))

listed = {}
for name, mod, target in rows:
    if (name, mod) in listed:
        errors.append(f"UPSTREAM.md lists {name} ({mod}) twice")
    listed[(name, mod)] = target

# 2. Code → ledger.
for mod, names in staged.items():
    for name in sorted(names):
        if (name, mod) not in listed:
            errors.append(f"{mod}.{name} is staged but not in UPSTREAM.md")

# 3. Ledger → code, and 4. duplicates upstream.
for (name, mod), target in listed.items():
    if name not in staged.get(mod, set()):
        errors.append(f"UPSTREAM.md lists {mod}.{name}, which is not defined there")
    tpath = REALS.joinpath(*target.split(".")).with_suffix(".agda")
    if not tpath.exists():
        errors.append(f"UPSTREAM.md: target {target} of {name} is not in lib/agda-reals")
    elif re.search(r"^\s*" + re.escape(name) + r"\s+:", tpath.read_text(), re.M):
        errors.append(f"{name} is already in agda-reals ({target}): use it and drop {mod}.{name}")

n = sum(len(v) for v in staged.values())
if errors:
    print("\n".join("FAIL: " + e for e in errors))
    sys.exit(1)
print(f"ok: {n} staged lemmas in {len(staged)} modules, all in UPSTREAM.md, none yet in agda-reals")
