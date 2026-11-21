#!/usr/bin/env python3
"""Remove the Quince imports a file does not need, keeping a removal
only when the module prints the same.

    opam exec --switch=. -- python3 scripts/prune_imports.py DIR [--dry-run]
        [--mem-max 2G] [--timeout 300]

DIR is a directory under theories/, as `AnalyticCombinatorics`. The tree
must be built (`make`), since the script reads the `.glob` files and the
dependency file dune writes. It is the method of the backlog line of
2026-11-12 ("needless imports outside `MDP/`"), run on the real tree as
the `Combinatorics/` batch of that line ran it:

  1. The files of DIR are taken in dependency order, so that each is
     built against the pruned files below it.
  2. A file's candidates are the modules of its `From Quince.<Dir>
     Require Import` commands whose `.glob` references none of the
     module's names, nor those of a module it re-exports (`Require
     Export`). An import command holding a comment is left alone.
  3. The file is printed as `scripts/print_modules.py` prints it
     (`Print Module`, `About` of each constant and `Print` of each
     transparent one, under `Set Printing All`, from a file that only
     `Require`s it), together with `Print Libraries`.
  4. All candidates are removed at once, the file is built with `dune
     build`, and printed again. If the build fails or a printing
     differs, the candidates are tried one at a time instead, each on
     top of the removals kept so far. A removal is kept only when the
     build succeeds and both printings are byte-identical, so a removal
     that changes which instance a statement uses, which libraries the
     module loads, or in which order, is not kept.
  5. A command that loses a module is written one module per line
     (docs/standards/imports-and-layers.md); the others are untouched.

Kernel (`HoTT`) imports and `Export` commands are never candidates: an
`Export` changes what the importers of the file see. With --dry-run the
candidates are listed and nothing is built or written.

Interrupted while trying a removal, the script writes the file back
with only the removals kept so far. It prints, for each file, the modules removed and the
candidates kept with the reason, and a summary; the full `make verify`
afterwards is the caller's. Standard library only, with
scripts/print_modules.py and scripts/importers.py beside it.
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importers  # noqa: E402
import print_modules  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUILD = os.path.join("_build", "default", "theories")

# An import command of a Quince directory, up to its module names.
QUINCE_IMPORT = re.compile(r"^(\s*)From\s+Quince\.([\w.]+)\s+Require\s+(Import|Export)\b")
# The end of a sentence: a dot followed by white space or the end.
SENTENCE_END = re.compile(r"\.(?=\s|$)")


def parse_commands(lines):
    """The Quince import commands of a file, as dicts with `start` and
    `end` (0-based, inclusive line numbers), `indent`, `dir`, `kind`
    ("Import" or "Export"), `modules` and `comment` (whether the command
    holds a comment). A command starts at the start of its line."""
    out = []
    i = 0
    while i < len(lines):
        m = QUINCE_IMPORT.match(lines[i])
        if not m:
            i += 1
            continue
        text = lines[i][m.end():]
        j = i
        end = SENTENCE_END.search(text)
        while end is None and j + 1 < len(lines):
            j += 1
            text += "\n" + lines[j]
            end = SENTENCE_END.search(text)
        body = text[:end.start()] if end else text
        trailing = text[end.end():] if end else ""
        out.append({"start": i, "end": j, "indent": m.group(1), "dir": m.group(2),
                    "kind": m.group(3), "modules": body.split(),
                    "comment": "(*" in body or "*)" in body or trailing.strip() != ""})
        i = j + 1
    return out


def module_path(cmd, name):
    """"Reals/Order" for module `Order` of `From Quince.Reals`."""
    return (cmd["dir"] + "." + name).replace(".", "/")


def remove_modules(lines, removals):
    """The lines of a file without the modules `removals`, a set of
    (command start line, module name). A command that loses a module is
    written one module per line; a command that loses all is deleted."""
    by_start = {}
    for start, name in removals:
        by_start.setdefault(start, set()).add(name)
    cmds = {c["start"]: c for c in parse_commands(lines)}
    out = []
    i = 0
    while i < len(lines):
        c = cmds.get(i)
        if c is None or i not in by_start:
            out.append(lines[i])
            i += 1
            continue
        for name in c["modules"]:
            if name not in by_start[i]:
                out.append(f"{c['indent']}From Quince.{c['dir']} Require {c['kind']} {name}.")
        i = c["end"] + 1
    return out


def glob_libraries(text):
    """The libraries a `.glob` file references, from its `R` lines
    (`R<start>:<end> <library> <module path> <name> <kind>`). A line of
    kind `lib` is an import command naming the library, not a use."""
    libs = set()
    for line in text.split("\n"):
        if line.startswith("R"):
            parts = line.split()
            if len(parts) >= 2 and parts[-1] != "lib":
                libs.add(parts[1])
    return libs


def logical(path):
    """"Reals/Order" as "Quince.Reals.Order"."""
    return "Quince." + path.replace("/", ".")


def reexport_closure(path, read_source):
    """The module `path` and every module it re-exports, through
    `Require Export` commands, transitively. `read_source(path)` gives
    a module's lines, or None."""
    seen = set()
    todo = [path]
    while todo:
        p = todo.pop()
        if p in seen:
            continue
        seen.add(p)
        src = read_source(p)
        if src is None:
            continue
        for c in parse_commands(src):
            if c["kind"] == "Export":
                todo.extend(module_path(c, n) for n in c["modules"])
    return seen


def candidates(lines, refs, read_source, self_path):
    """(command start line, module name) of the imports whose re-export
    closure the file never references; `refs` are the referenced
    libraries, as logical names."""
    out = []
    for c in parse_commands(lines):
        if c["kind"] != "Import" or c["comment"]:
            continue
        for name in c["modules"]:
            p = module_path(c, name)
            if p == self_path:
                continue
            if not any(logical(q) in refs for q in reexport_closure(p, read_source)):
                out.append((c["start"], name))
    return out


def dependency_order(files, deps):
    """`files` ("Dir/File") so that each comes after the files of the
    list it requires, directly or not; ties in name order."""
    rest = set(files)
    order = []
    while rest:
        ready = sorted(f for f in rest if not (deps.get(f, set()) & rest))
        if not ready:  # a cycle cannot happen in a build; keep going
            ready = sorted(rest)[:1]
        order.extend(ready)
        rest -= set(ready)
    return order


class Pruner:
    def __init__(self, mem_max, timeout):
        self.work = tempfile.mkdtemp(prefix="prune-imports-")
        self.runner = print_modules.Runner(os.path.join(ROOT, BUILD), self.work, mem_max)
        self.timeout = timeout

    def source(self, path):
        f = os.path.join(ROOT, "theories", path + ".v")
        if not os.path.isfile(f):
            return None
        with open(f, encoding="utf-8") as h:
            return h.read().split("\n")

    def write(self, path, lines):
        with open(os.path.join(ROOT, "theories", path + ".v"), "w", encoding="utf-8") as h:
            h.write("\n".join(lines))

    def build(self, path):
        try:
            r = subprocess.run(["dune", "build", f"theories/{path}.vo"], cwd=ROOT,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                               timeout=self.timeout)
            return r.returncode == 0
        except subprocess.TimeoutExpired:
            return False

    def printing(self, path):
        """The module's printing and its `Print Libraries`, or None."""
        printed = print_modules.print_batch(self.runner, [path])
        libs = self.runner.run([path], ["Print Libraries."], printing_all=False)
        if printed is None or libs is None:
            return None
        return printed[path] + "\n## Print Libraries\n" + libs[0]

    def attempt(self, path, lines, removals, base):
        """Whether the file without `removals` builds and prints as `base`."""
        self.write(path, remove_modules(lines, removals))
        return self.build(path) and self.printing(path) == base

    def prune(self, path, lines, cands):
        """(kept removals, [(candidate, reason)]) for one file. The file
        is left with the kept removals, and built."""
        if not self.build(path):
            return set(), [(c, "the file does not build before pruning") for c in cands]
        base = self.printing(path)
        if base is None:
            return set(), [(c, "the file could not be printed") for c in cands]
        kept, needed = set(), []
        try:
            if not self.attempt(path, lines, set(cands), base):
                for c in cands:
                    if self.attempt(path, lines, kept | {c}, base):
                        kept.add(c)
                    else:
                        needed.append((c, "build fails or printing differs"))
            else:
                kept = set(cands)
        finally:
            self.write(path, remove_modules(lines, kept))
            self.build(path)
        return kept, needed


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("dir")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--mem-max", default="2G")
    ap.add_argument("--timeout", type=int, default=300,
                    help="seconds for one file's dune build")
    args = ap.parse_args(argv)
    os.chdir(ROOT)
    top = os.path.join("theories", args.dir)
    files = sorted(os.path.relpath(os.path.join(d, n), "theories")[:-2]
                   for d, _, names in os.walk(top) for n in names if n.endswith(".v"))
    with open(importers.DEPS_FILE, encoding="utf-8") as h:
        deps = importers.parse_deps(h.read())
    pruner = Pruner(None if args.mem_max == "0" else args.mem_max, args.timeout)
    total_cands = total_kept = 0
    for path in dependency_order(files, deps):
        lines = pruner.source(path)
        with open(os.path.join(BUILD, path + ".glob"), encoding="utf-8") as h:
            refs = glob_libraries(h.read())
        cands = candidates(lines, refs, pruner.source, path)
        total_cands += len(cands)
        if not cands:
            print(f"{path}: no candidate")
            continue
        names = lambda cs: " ".join(sorted(module_path_of(lines, c) for c in cs))
        if args.dry_run:
            print(f"{path}: candidates {names(cands)}")
            continue
        kept, needed = pruner.prune(path, lines, cands)
        total_kept += len(kept)
        print(f"{path}: removed {names(kept) or '(none)'}"
              + "".join(f"; kept {module_path_of(lines, c)} ({why})" for c, why in needed),
              flush=True)
    print(f"{len(files)} files, {total_cands} candidates"
          + ("" if args.dry_run else f", {total_kept} removed"))
    return 0


def module_path_of(lines, cand):
    start, name = cand
    for c in parse_commands(lines):
        if c["start"] == start:
            return module_path(c, name)
    return name


if __name__ == "__main__":
    sys.exit(main())
