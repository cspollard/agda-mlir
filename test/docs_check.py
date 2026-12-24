#!/usr/bin/env python3
"""Fast checks that the documents match the repository (`make docs-check`).

1. Relative links and anchors in every tracked Markdown file resolve.
2. In the current documents, every backticked module name and source
   path exists.
3. In the current documents, every `make` target named exists, and every
   .PHONY target of the Makefile is named in README.md.

Historical documents and the work log are not held to 2 and 3.  Status
lines and measured numbers are not checked at all.
"""

import pathlib
import re
import subprocess
import sys

# The documents that describe the repository as it is now.  PLAN.md only
# counts from "## 5. Status" to the next section.
CURRENT = ["README.md", "CLAUDE.md", "docs/TRUST.md", "docs/STYLE.md",
           "docs/PERFORMANCE.md", "PLAN.md"]
PATH_ROOTS = ("src/", "test/", "runtime/", "bench/", "docs/", "lib/",
              ".github/", ".githooks/")

FENCE = re.compile(r"^\s*(```|~~~)")
CODE = re.compile(r"`([^`]+)`")
LINK = re.compile(r"\[(?:[^\[\]]|\[[^\]]*\])*\]\(\s*<?([^)\s>]+)>?[^)]*\)")
MODULE = re.compile(r"[A-Z][A-Za-z0-9]*(?:\.[A-Z][A-Za-z0-9]*)+")


def split_fences(text):
    """(prose, code): the text outside and inside fenced blocks."""
    prose, code, inside = [], [], False
    for line in text.split("\n"):
        if FENCE.match(line):
            inside = not inside
            continue
        (code if inside else prose).append(line)
    return "\n".join(prose), "\n".join(code)


def anchors(text):
    """The anchors GitHub gives the headings of a Markdown text."""
    seen, out = {}, set()
    for line in split_fences(text)[0].split("\n"):
        m = re.match(r"#{1,6}\s+(.*?)\s*#*\s*$", line)
        if not m:
            continue
        title = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", m.group(1))
        slug = re.sub(r"[^\w\- ]", "", title.lower()).replace(" ", "-")
        n = seen.get(slug, 0)
        seen[slug] = n + 1
        out.add(slug if n == 0 else f"{slug}-{n}")
    return out


def check_links(root, files):
    errors = []
    for name in files:
        here = root / name
        # Links can wrap over lines; code spans and blocks are not links.
        prose = CODE.sub("`x`", split_fences(here.read_text())[0])
        for target in LINK.findall(prose):
            if re.match(r"[a-z]+:", target):
                continue
            path, _, anchor = target.partition("#")
            dest = here.parent / path if path else here
            if not dest.exists():
                errors.append(f"{name}: broken link {target}")
            elif anchor and dest.suffix == ".md" \
                    and anchor not in anchors(dest.read_text()):
                errors.append(f"{name}: no heading for {target}")
    return errors


def current_text(root, name):
    text = (root / name).read_text()
    if name != "PLAN.md":
        return text
    m = re.search(r"^## 5\. .*?(?=^## |\Z)", text, re.M | re.S)
    if not m:
        return None
    # The dated entries of the work log record what was true then.
    return "\n\n".join(p for p in m.group(0).split("\n\n")
                       if not p.startswith("**20"))


def modules(root):
    """Module name to file, for this project, agda-reals and agda-nn."""
    names = {}
    for top in (root / "lib/agda-reals/src", root / "lib/agda-nn/src",
                root / "src"):
        for p in top.rglob("*.agda"):
            parts = p.relative_to(top).with_suffix("").parts
            # A document may drop leading components (`Linear.Deriv`), or
            # name a directory of modules (`UAT.Link`).
            for i in range(len(parts)):
                names.setdefault(".".join(parts[i:]), []).append(p)
                for j in range(i + 2, len(parts)):
                    names.setdefault(".".join(parts[i:j]), [])
    return names


def declares(path, name, keyword=r"(?:record |data |module )?"):
    decl = rf"^\s*{keyword}{re.escape(name)}(?!\S)"
    return re.search(decl, path.read_text(), re.M)


def exists(name, known):
    """A module, something a module declares, or a submodule of one."""
    if name in known:
        return True
    module, _, last = name.rpartition(".")
    if any(declares(p, last) for p in known.get(module, [])):
        return True
    # `Net.Tree`: both declared inside the same file.
    return "." not in module and any(
        declares(p, module, "module ") and declares(p, last, "module ")
        for paths in known.values() for p in paths)


def make_info(root):
    text = (root / "Makefile").read_text().replace("\\\n", " ")
    targets = set(re.findall(r"^([A-Za-z0-9_-]+):(?!=)", text, re.M))
    phony = [t for line in re.findall(r"^\.PHONY:(.*)$", text, re.M)
             for t in line.split()]
    return targets | set(phony), phony


def named_targets(command):
    """The targets of the `make …` in a line of code, if it has one."""
    m = re.search(r"(?:^|\s)make\s+(.*)", command.split("#")[0])
    if not m:
        return []
    out = []
    for word in m.group(1).split():
        if word in ("&&", ";", "|"):
            break
        if re.fullmatch(r"[a-z][a-z0-9*-]*", word):
            out.append(word)
    return out


def check_current(root, files):
    errors = []
    known = modules(root)
    targets, phony = make_info(root)
    in_readme = set()
    for name in files:
        text = current_text(root, name)
        if text is None:
            errors.append(f"{name}: section '## 5.' not found")
            continue
        prose, code = split_fences(text)
        spans = [s.replace("\n", " ") for s in CODE.findall(prose)]
        for s in spans:
            if s.startswith(PATH_ROOTS):
                if not re.search(r"[*…<{ ]", s) and not (root / s).exists():
                    errors.append(f"{name}: no such path `{s}`")
            elif MODULE.fullmatch(s) and not exists(s, known):
                errors.append(f"{name}: no such module `{s}`")
        commands = [s for s in spans if s.startswith(("make ", "docker "))]
        for command in commands + code.split("\n"):
            for t in named_targets(command):
                if name == "README.md":
                    in_readme.add(t)
                if "*" in t:
                    ok = any(re.fullmatch(t.replace("*", ".*"), k)
                             for k in targets)
                else:
                    ok = t in targets
                if not ok:
                    errors.append(f"{name}: no such make target '{t}'")
    if "README.md" in files:
        for t in phony:
            if t not in in_readme:
                errors.append(f"README.md: make target '{t}' is not listed")
    return errors


def check(root, markdown, current):
    return check_links(root, markdown) + check_current(root, current)


def main():
    root = pathlib.Path(__file__).resolve().parent.parent
    listed = subprocess.run(
        ["git", "-C", str(root), "ls-files", "*.md"],
        capture_output=True, text=True, check=True).stdout.split("\n")
    markdown = [f for f in listed if f and (root / f).exists()
                and not f.startswith("lib/")]
    errors = check(root, markdown, CURRENT)
    for e in errors:
        print("FAIL:", e)
    if errors:
        sys.exit(1)
    print(f"ok: links in {len(markdown)} Markdown files, names and make "
          f"targets in {len(CURRENT)}")


if __name__ == "__main__":
    main()
