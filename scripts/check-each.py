#!/usr/bin/env python3
"""Type-check ROOTS and every module of src/ and lib/agda-reals/src/ they
import, one Agda process per module, in dependency order (after
agda-reals' script of the same name).

A single process keeps memory from every module it has checked, and a
cold check of the whole tree can go over the 4 GB cap even though each
module stays under it.  With one process per module, a process only
loads the interfaces of its dependencies.

A module whose interface is newer than its source and than the
interfaces of its imports is skipped.  The roots are never skipped, and
Agda rechecks whatever their hashes show to be stale, so a wrong skip
costs memory, not soundness.

Usage: check-each.py ROOT... -- AGDA [AGDA_ARGS...]
"""
import os
import re
import subprocess
import sys
import time
from pathlib import Path

TOP = Path(__file__).resolve().parent.parent
PROJECTS = [TOP, TOP / "lib" / "agda-reals"]
IMPORT = re.compile(r"^\s*(?:open\s+)?import\s+([^\s;()]+)", re.M)


def source_of(mod):
    rel = Path("src", *mod.split(".")).with_suffix(".agda")
    return next((p / rel for p in PROJECTS if (p / rel).exists()), None)


def interface_time(src):
    """The modification time of src's interface, or None without one."""
    for project in PROJECTS:
        if src.is_relative_to(project / "src"):
            rel = src.relative_to(project).with_suffix(".agdai")
            times = [p.stat().st_mtime
                     for p in project.glob(f"_build/*/agda/{rel}")]
            return max(times, default=None)
    return None


order, deps = [], {}


def visit(src):
    if src in deps:
        return
    text = re.sub(r"--.*", "", src.read_text())
    deps[src] = [q for q in map(source_of, IMPORT.findall(text)) if q]
    for q in deps[src]:
        visit(q)
    order.append(src)


def up_to_date(src):
    mine = interface_time(src)
    if mine is None or mine < src.stat().st_mtime:
        return False
    theirs = [interface_time(q) for q in deps[src]]
    return all(t is not None and t <= mine for t in theirs)


def main():
    split = sys.argv.index("--")
    roots = [Path(r).resolve() for r in sys.argv[1:split]]
    agda = sys.argv[split + 1:]
    for root in roots:
        visit(root)
    for src in order:
        if src not in roots and up_to_date(src):
            continue
        rel = src.relative_to(TOP)
        start = time.time()
        code = subprocess.run(agda + [str(src)], capture_output=True, text=True)
        if code.returncode != 0:
            sys.stdout.write(code.stdout + code.stderr)
            print(f"FAILED: {rel}")
            sys.exit(code.returncode)
        print(f"{time.time() - start:6.1f}s  {rel}", flush=True)
        # Agda leaves an unchanged interface alone; mark it as current.
        for project in PROJECTS:
            if src.is_relative_to(project / "src"):
                name = src.relative_to(project).with_suffix(".agdai")
                for p in project.glob(f"_build/*/agda/{name}"):
                    os.utime(p)


main()
