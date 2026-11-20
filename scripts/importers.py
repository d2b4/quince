#!/usr/bin/env python3
"""Count the files that import a file of theories/, directly or through
other files.

    python3 scripts/importers.py theories/Reals/Dedekind.v [more files]

prints, for each file named, how many files of theories/ depend on it
and how many files there are. A change to a file rebuilds every one of
its importers, so the count says what the change costs to verify
(docs/process/reviewing.md, "Cosmetic findings"). With no file named it prints every file over the
threshold given by --over, largest first.

The imports are read as dune resolved them, from the dependency file of
the theory (the one scripts/check_standards.py reads for the kernel
line), so the tree must have been built.
"""

import argparse
import os
import sys

DEPS_FILE = "_build/default/theories/.Quince.theory.d"


def parse_deps(text):
    """The direct imports of each file: {"Reals/Order": {"Reals/Axioms", ...}}.

    A line of the dependency file names a file's products, a colon, its
    source and the .vo files it requires. Only the .vo line of each file
    is read, and only requirements inside theories/ (relative paths)."""
    direct = {}
    for line in text.splitlines():
        head, sep, tail = line.partition(": ")
        targets = head.split()
        if not sep or not targets or not targets[0].endswith(".vo"):
            continue
        direct[targets[0][:-3]] = {
            dep[:-3] for dep in tail.split()
            if dep.endswith(".vo") and not os.path.isabs(dep)
        }
    return direct


def importers(direct, module):
    """The files that depend on `module`, directly or through other files."""
    reverse = {}
    for src, deps in direct.items():
        for dep in deps:
            reverse.setdefault(dep, set()).add(src)
    found, todo = set(), [module]
    while todo:
        for src in reverse.get(todo.pop(), ()):
            if src not in found:
                found.add(src)
                todo.append(src)
    return found


def module_of(path):
    """"theories/Reals/Order.v", "Reals/Order.v" or "Reals/Order" as "Reals/Order"."""
    path = path.removeprefix("theories/")
    return path[:-2] if path.endswith(".v") else path


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("files", nargs="*", help="files under theories/")
    parser.add_argument("--over", type=int, default=None,
                        help="with no file: list every file with more importers than this")
    parser.add_argument("--root", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    args = parser.parse_args(argv)
    deps = os.path.join(args.root, DEPS_FILE)
    if not (os.path.isfile(deps) and os.path.getsize(deps) > 0):
        print(f"importers: {DEPS_FILE} is missing or empty (run make first)", file=sys.stderr)
        return 2
    with open(deps, encoding="utf-8", errors="surrogateescape") as h:
        direct = parse_deps(h.read())
    total = len(direct)
    if args.files:
        status = 0
        for name in args.files:
            module = module_of(name)
            if module not in direct:
                print(f"importers: no entry for theories/{module}.v (build it first)", file=sys.stderr)
                status = 2
                continue
            print(f"{len(importers(direct, module))} of {total} files import theories/{module}.v")
        return status
    if args.over is None:
        parser.error("name a file, or give --over N")
    counts = sorted(((len(importers(direct, m)), m) for m in direct), reverse=True)
    for count, module in counts:
        if count > args.over:
            print(f"{count}\ttheories/{module}.v")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
