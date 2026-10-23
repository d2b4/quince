#!/usr/bin/env python3
"""Compute the closed core of Coq-HoTT and list the kernel modules outside it.

The owner's decision of 2026-10-23 (docs/standards/kernel.md): the kernel
is the closed core of HoTT, and a module the core does not use is
re-proved. The core is computed from the Require graph of the Coq-HoTT
sources installed in the repository's opam switch, as `rocq dep` reads
it: the smallest set of modules closed under Require that contains

- every module of Basics, Types, Tactics and Axioms (paths, equivalences,
  the universe and axiom settings), and
- every module of a kernel directory that declares a Private Inductive
  (a higher inductive type's trusted encoding, which user code cannot
  declare again), except those in EXCLUDED_SEEDS.

By the owner's decision of 2026-10-23 on the seeds, HIT/Interval is not a
seed (no core module loads it; it is re-proved as the suspension of the
unit type), and the modules in EXEMPT, which hold only notations, are
neither in the core nor listed: Utf8, and Utf8Minimal, which Utf8
re-exports.

A module of a kernel directory (check_standards.KERNEL_MODULES, less
REPROVE_MODULES) outside that set is listed, with its non-blank lines and
how Quince uses it when the list is written: "imported" when a Quince
file names it, "loaded" when only a kernel module Quince imports loads
it, "-" otherwise. An aggregator, a file of Require Export lines only,
is marked "aggregator" in a fourth column.

check_standards.py reads the list: a Quince file may import a listed
module only while it is marked "imported" there.

Usage: kernel_core.py [--write]   (prints the list; --write replaces
scripts/kernel_outside_core.txt, whose first lines record the Coq-HoTT
version and the counts). Needs `make` first for Quince's dependencies.
Standard library only.
"""

import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import check_standards  # noqa: E402

HOTT = os.path.join(ROOT, "_opam", "lib", "coq", "user-contrib", "HoTT")
OUT = os.path.join(HERE, "kernel_outside_core.txt")
SEED_DIRS = ("Basics", "Types", "Tactics", "Axioms")
EXCLUDED_SEEDS = ("HIT/Interval",)
EXEMPT = ("Utf8", "Utf8Minimal")


def sources(top):
    """The .v files under top, as paths relative to it."""
    found = []
    for d, _, names in os.walk(top):
        found += [os.path.relpath(os.path.join(d, n), top) for n in names if n.endswith(".v")]
    return sorted(found)


def rocq_dep(args, cwd):
    """Each target .vo of `rocq dep` with the .vo files it depends on."""
    cmd = ["opam", "exec", "--switch=" + ROOT, "--", "rocq", "dep", "-noinit"] + args
    out = subprocess.run(cmd, cwd=cwd, check=True, stdout=subprocess.PIPE).stdout.decode()
    graph = {}
    for line in out.splitlines():
        lhs, _, rhs = line.partition(":")
        target = lhs.split()[0]
        if target.endswith(".vo"):
            graph[target] = [t for t in rhs.split() if t.endswith(".vo")]
    return graph


def hott_module(path):
    """The module path below HoTT/ of a .vo or .v path, or None."""
    m = re.search(r"\.vo?$", path)
    return re.sub(r".*/user-contrib/HoTT/", "", path[:m.start()]) if m else None


def main():
    files = sources(HOTT)
    graph = {hott_module(k): {hott_module(d) for d in v} - {hott_module(k)}
             for k, v in rocq_dep(["-R", ".", "HoTT"] + files, HOTT).items()}

    kernel = re.compile("^(" + check_standards.KERNEL_MODULES + ")$")
    moved = re.compile("^(" + check_standards.REPROVE_MODULES + ")(/|$)")

    def in_kernel(m):
        return bool(kernel.search(m.split("/")[0])) and not moved.search(m)

    def text(m):
        with open(os.path.join(HOTT, m + ".v"), encoding="utf-8") as h:
            return h.read()

    def closure(seed):
        seen, todo = set(), list(seed)
        while todo:
            m = todo.pop()
            if m not in seen:
                seen.add(m)
                todo += graph.get(m, ())
        return seen

    private = [m for m in graph if in_kernel(m) and re.search(r"^\s*(Local\s+|Cumulative\s+)*Private\s+(Cumulative\s+)?Inductive", text(m), re.M)
               and m not in EXCLUDED_SEEDS]
    core = closure([m for m in graph if m.split("/")[0] in SEED_DIRS] + private)

    theories = os.path.join(ROOT, "theories")
    qfiles = [os.path.join("theories", f) for f in sources(theories)]
    qgraph = rocq_dep(["-R", "theories", "Quince", "-Q", HOTT, "HoTT"] + qfiles, ROOT)
    imported = {hott_module(d) for ds in qgraph.values() for d in ds if "/user-contrib/HoTT/" in d}
    loaded = closure(imported)

    def aggregator(m):
        body = re.sub(r"\(\*.*?\*\)", "", text(m), flags=re.S)
        return all(re.match(r"^(From \S+ )?Require Export\b", s.strip()) for s in body.split(".\n") if s.strip())

    def lines(m):
        return sum(1 for l in text(m).splitlines() if l.strip())

    outside = sorted(m for m in graph if in_kernel(m) and m not in core and m not in EXEMPT)
    rows = []
    for m in outside:
        use = "imported" if m in imported else ("loaded" if m in loaded else "-")
        rows.append(f"{m}\t{lines(m)}\t{use}" + ("\taggregator" if aggregator(m) else ""))
    real = [m for m in outside if not aggregator(m)]
    kernel_all = [m for m in graph if in_kernel(m)]
    head = [
        "# Kernel modules outside the closed core of Coq-HoTT; written by scripts/kernel_core.py.",
        "# Coq-HoTT: the sources installed in the switch (the pin of quince.opam, fd312335).",
        f"# Kernel-directory modules: {len(kernel_all)}, {sum(lines(m) for m in kernel_all)} non-blank lines;"
        f" in the core: {len(kernel_all) - len(outside) - len(EXEMPT)}; exempt: {len(EXEMPT)}; outside: {len(outside)} ({len(real)} besides"
        f" aggregators), {sum(lines(m) for m in real)} lines.",
        f"# Private-inductive seeds: {' '.join(sorted(private))}; excluded: {' '.join(EXCLUDED_SEEDS)}.",
        f"# Exempt (notations only): {' '.join(EXEMPT)}.",
        "# Columns: module, non-blank lines, Quince's use (imported, loaded, -), aggregator.",
    ]
    out = "\n".join(head + rows) + "\n"
    if "--write" in sys.argv[1:]:
        with open(OUT, "w", encoding="utf-8") as h:
            h.write(out)
    else:
        sys.stdout.write(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
