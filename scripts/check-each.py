#!/usr/bin/env python3
"""Type-check ROOTS and every module of src/, lib/agda-reals/src/ and
lib/agda-nn/src/ they import, one Agda process per module, in dependency
order (after agda-reals' script of the same name).

A single process keeps memory from every module it has checked, and a
cold check of the whole tree can go over the 4 GB cap even though each
module stays under it.  With one process per module, a process only
loads the interfaces of its dependencies.

A module is skipped if it has an interface and its key is the one
recorded when it last checked (in its project's _build/check-each.json,
so removing a _build forgets its record with its interfaces).  The key
hashes its source, the keys of its imports, the projects' .agda-lib
files and the Agda command and version.  File times play no part, so
_build directories restored into a fresh checkout (CI) still count.  The
roots are never skipped, and Agda rechecks whatever its own hashes show
to be stale, so a wrong skip costs memory, not soundness.

Usage: check-each.py ROOT... -- AGDA [AGDA_ARGS...]
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

TOP = Path(__file__).resolve().parent.parent
PROJECTS = [TOP, TOP / "lib" / "agda-reals", TOP / "lib" / "agda-nn"]
IMPORT = re.compile(r"^\s*(?:open\s+)?import\s+([^\s;()]+)", re.M)


def source_of(mod):
    rel = Path("src", *mod.split(".")).with_suffix(".agda")
    return next((p / rel for p in PROJECTS if (p / rel).exists()), None)


def project_of(src):
    return next(p for p in PROJECTS if src.is_relative_to(p / "src"))


def has_interface(src):
    project = project_of(src)
    rel = src.relative_to(project).with_suffix(".agdai")
    return any(project.glob(f"_build/*/agda/{rel}"))


def digest(*parts):
    return hashlib.sha256(b"\0".join(parts)).hexdigest()


order, deps = [], {}


def visit(src):
    if src in deps:
        return
    text = re.sub(r"--.*", "", src.read_text())
    deps[src] = [q for q in map(source_of, IMPORT.findall(text)) if q]
    for q in deps[src]:
        visit(q)
    order.append(src)


def keys(agda):
    """The key of each module of order, which lists imports first."""
    version = subprocess.run([agda[0], "--version"], capture_output=True,
                             check=True).stdout
    libs = [f.read_bytes() for p in PROJECTS
            for f in sorted(p.glob("*.agda-lib"))]
    common = digest(version, " ".join(agda).encode(), *libs)
    key = {}
    for src in order:
        # An import cycle leaves a key missing; Agda reports the cycle.
        key[src] = digest(common.encode(), src.read_bytes(),
                          *(key.get(q, "").encode() for q in deps[src]))
    return key


def record_file(project):
    return project / "_build" / "check-each.json"


def load(project):
    path = record_file(project)
    return json.loads(path.read_text()) if path.exists() else {}


def save(project, record):
    path = record_file(project)
    path.parent.mkdir(exist_ok=True)
    tmp = path.with_name(f"{path.name}.{os.getpid()}")
    tmp.write_text(json.dumps(record, indent=0, sort_keys=True) + "\n")
    tmp.replace(path)


def main():
    split = sys.argv.index("--")
    roots = [Path(r).resolve() for r in sys.argv[1:split]]
    agda = sys.argv[split + 1:]
    for root in roots:
        visit(root)
    key = keys(agda)
    records = {p: load(p) for p in PROJECTS}
    for src in order:
        rel = src.relative_to(TOP)
        project = project_of(src)
        name = str(src.relative_to(project))
        if (src not in roots and records[project].get(name) == key[src]
                and has_interface(src)):
            continue
        start = time.time()
        code = subprocess.run(agda + [str(src)], capture_output=True, text=True)
        if code.returncode != 0:
            sys.stdout.write(code.stdout + code.stderr)
            print(f"FAILED: {rel}")
            sys.exit(code.returncode)
        print(f"{time.time() - start:6.1f}s  {rel}", flush=True)
        records[project][name] = key[src]
        save(project, records[project])


main()
