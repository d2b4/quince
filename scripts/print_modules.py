#!/usr/bin/env python3
"""Print every module of a built theory under `Set Printing All`, and
compare two such printings.

    python3 scripts/print_modules.py print TREE OUT [--jobs N] [--batch K]
                                     [--only Dir/File ...]
    python3 scripts/print_modules.py compare BASE NEW

`print` reads the compiled theory TREE (a `_build/default/theories`, or
a copy of one) and writes, for each module `Dir/File`, the file
`OUT/Dir/File.txt` with

  - `Print Module` of the module and of each module nested in it;
  - for each constant, `About` without its source position, which gives
    its type, implicit arguments and whether it is opaque;
  - `Print` of each transparent constant, which gives its body. Opaque
    bodies are not printed: a proof may change while its statement
    stays.

Each module is printed from a scratch file that only `Require`s it,
never `Import`s it, so names print the same way in two runs. Each
compile runs under a memory cap (--mem-max, through `systemd-run`): a
batch of 40 modules grew to 5.8 GB, one module alone took at most 0.64
GB (`Categories/GlueProducts`, 15 MB printed, 2026-11-20). A module
that fails gets a file that starts `## FAILED`. A transparent constant
whose `Print` fails alone under the cap is printed without `Set
Printing All` (7 at f873fcaa, all equivalences of a record with a sigma
type), and gets `## UNPRINTED` if that fails too.

`compare` lists the modules whose files differ, exist on one side only,
or have a part that could not be printed; its exit status is 1 if there
is any. It also lists, without failing, each body compared without
`Set Printing All`, whose implicit arguments were not compared.

This is the comparison of the backlog's line of 2026-11-12 ("needless
imports"), run over the whole tree at once. `rocq` must be on PATH, as
in `opam exec --switch=<quince> -- python3 scripts/print_modules.py ...`.
Standard library only.
"""

import argparse
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
import tempfile

FLAGS = ["-noinit", "-indices-matter"]

# A name in printed output: anything up to a space, a colon, a dot
# or a bracket. Rocq identifiers may hold Unicode letters and quotes.
NAME = r"[^\s:.()\[\]{}@]+"
DEFINITION = re.compile(r"(?<![\w'.])(?:Definition|Parameter)\s+(" + NAME + r")\s*:")
SUBMODULE = re.compile(r"(?<![\w'.])Module\s+(?!Type\b)(" + NAME + r")")
ABOUT_STATE = re.compile(r"^(\S+) is (transparent|opaque)$", re.M)
EXPANDS = re.compile(r"^Expands to: Constant (\S+)$", re.M)
WEAK = re.compile(r"^## Print without Printing All (\S+)$", re.M)
DECLARED = re.compile(r"^Declared in library .*$\n?", re.M)


def modules_of(tree):
    """The modules of a compiled tree, as "Dir/File", sorted."""
    found = []
    for d, dirs, names in os.walk(tree):
        dirs.sort()
        for n in sorted(names):
            if n.endswith(".vo"):
                rel = os.path.relpath(os.path.join(d, n[:-3]), tree)
                found.append(rel.replace(os.sep, "/"))
    return sorted(found)


def logical(module):
    """"Reals/Order" as "Quince.Reals.Order"."""
    return "Quince." + module.replace("/", ".")


def struct_body(printed):
    """The part of a `Print Module` output after its header, where the
    items are. The header names the module itself."""
    k = printed.find(":= Struct")
    return printed[k + len(":= Struct"):] if k >= 0 else ""


def items(printed):
    """(constants, submodules) named in one `Print Module` output, in
    the order printed. A transparent constant prints as `Definition`, an
    opaque one as `Parameter`. Inductive types are printed whole by
    `Print Module` and need nothing more."""
    body = struct_body(printed)
    return DEFINITION.findall(body), SUBMODULE.findall(body)


def about_state(text):
    """"transparent" or "opaque" from an `About` output, or None."""
    m = ABOUT_STATE.search(text)
    return m.group(2) if m else None


def clean_about(text):
    """An `About` output without its source position, which moves when
    a line above the declaration changes length."""
    return DECLARED.sub("", text)


class Runner:
    """Runs scratch files that `Require` modules of TREE, each command's
    output sent by `Redirect` to its own file."""

    def __init__(self, tree, work, mem_max=None):
        self.tree = os.path.abspath(tree)
        self.work = work
        self.last_error = ""
        # A cap on each compile's memory, so that one large term cannot
        # take the memory of the machine's other builds.
        self.prefix = ([] if not mem_max else
                       ["systemd-run", "--user", "--scope", "--quiet",
                        "-p", f"MemoryMax={mem_max}", "-p", "MemorySwapMax=0"])

    def run(self, requires, commands, printing_all=True):
        """Run `commands` (a list of command strings) after requiring
        `requires`; return the list of their outputs, or None if the
        compile failed. Each command's output is redirected to a file."""
        d = tempfile.mkdtemp(dir=self.work)
        try:
            lines = [f"Require {' '.join(logical(m) for m in requires)}.",
                     "Set Printing Width 100."]
            if printing_all:
                lines.append("Set Printing All.")
            for i, c in enumerate(commands):
                lines.append(f'Redirect "{d}/o{i}" {c}')
            src = os.path.join(d, "P.v")
            with open(src, "w", encoding="utf-8") as f:
                f.write("\n".join(lines) + "\n")
            r = subprocess.run(
                [*self.prefix, "rocq", "compile", "-R", self.tree, "Quince", *FLAGS,
                 "-o", os.path.join(d, "P.vo"), src],
                cwd=d, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True)
            if r.returncode != 0:
                self.last_error = r.stdout[-2000:]
                return None
            outs = []
            for i in range(len(commands)):
                with open(os.path.join(d, f"o{i}.out"), encoding="utf-8") as f:
                    outs.append(f.read())
            return outs
        finally:
            shutil.rmtree(d, ignore_errors=True)


def print_batch(runner, batch):
    """{module: printed text} for the modules of `batch`, or None if a
    compile failed before the last pass. A transparent constant whose
    `Print` fails even alone (as one that takes more memory than the
    cap) is printed without `Set Printing All`, under a header that says
    so, which `compare` lists; one that fails then too is marked `##
    UNPRINTED`, which `compare` reports as unchecked."""
    # Pass 1 and more: Print Module, until no new nested module.
    mods = {m: [] for m in batch}          # module -> [(path, output)]
    consts = {m: [] for m in batch}        # module -> [full constant name]
    todo = [(m, logical(m)) for m in batch]
    while todo:
        outs = runner.run(batch, [f"Print Module {p}." for _, p in todo])
        if outs is None:
            return None
        nxt = []
        for (m, path), out in zip(todo, outs):
            mods[m].append((path, out))
            defs, subs = items(out)
            consts[m].extend(f"{path}.{c}" for c in defs)
            nxt.extend((m, f"{path}.{s}") for s in subs)
        todo = nxt
    # About each constant.
    names = [c for m in batch for c in consts[m]]
    abouts = runner.run(batch, [f"About {c}." for c in names]) if names else []
    if abouts is None:
        return None
    about = dict(zip(names, abouts))
    # Print each transparent constant; on a failure, one at a time.
    transparent = [c for c in names if about_state(about[c]) == "transparent"]
    prints = runner.run(batch, [f"Print {c}." for c in transparent]) if transparent else []
    weak = set()
    if prints is None:
        prints = []
        for c in transparent:
            one = runner.run(batch, [f"Print {c}."])
            if one is None:
                # Printing its implicit arguments can take more than the
                # cap: `Numbers/Cuts.issig_cut` passed 6 GB under `Set
                # Printing All`, and 3 GB with `Set Printing Implicit`
                # alone, but takes 0.13 GB and 23 KB without them.
                one = runner.run(batch, [f"Print {c}."], printing_all=False)
                if one is not None:
                    weak.add(c)
            prints.append(None if one is None else one[0])
    printed = dict(zip(transparent, prints))
    result = {}
    for m in batch:
        parts = []
        for path, out in mods[m]:
            parts.append(f"## Print Module {path}\n{out}")
        for c in consts[m]:
            parts.append(f"## About {c}\n{clean_about(about[c])}")
            if c in printed:
                if printed[c] is None:
                    parts.append(f"## UNPRINTED {c}\n")
                elif c in weak:
                    parts.append(f"## Print without Printing All {c}\n{printed[c]}")
                else:
                    parts.append(f"## Print {c}\n{printed[c]}")
        result[m] = "\n".join(parts)
    return result


def print_job(tree, out, work, batch, mem_max=None):
    """Print `batch` and write its files; return the modules that failed."""
    runner = Runner(tree, work, mem_max)
    result = print_batch(runner, batch)
    failed = []
    if result is None and len(batch) > 1:
        result = {}
        for m in batch:
            one = print_batch(runner, [m])
            if one is None:
                failed.append(m)
                result[m] = f"## FAILED {m}\n{runner.last_error}"
            else:
                result.update(one)
    elif result is None:
        failed = list(batch)
        result = {batch[0]: f"## FAILED {batch[0]}\n{runner.last_error}"}
    for m, text in result.items():
        path = os.path.join(out, m + ".txt")
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
    return failed


def batches(modules, size):
    return [modules[i:i + size] for i in range(0, len(modules), size)]


def cmd_print(args):
    modules = args.only or modules_of(args.tree)
    os.makedirs(args.out, exist_ok=True)
    work = tempfile.mkdtemp(prefix="print-work-", dir=args.out)
    failed = []
    jobs = batches(modules, args.batch)
    try:
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            futs = [pool.submit(print_job, args.tree, args.out, work, b, args.mem_max)
                    for b in jobs]
            for k, fut in enumerate(concurrent.futures.as_completed(futs), 1):
                failed.extend(fut.result())
                if k % 200 == 0 or k == len(futs):
                    print(f"{k}/{len(futs)} batches", file=sys.stderr, flush=True)
    finally:
        shutil.rmtree(work, ignore_errors=True)
    for m in sorted(failed):
        print(f"FAILED {m}", file=sys.stderr)
    print(f"printed {len(modules) - len(failed)} of {len(modules)} modules")
    return 1 if failed else 0


def listing(root):
    found = set()
    for d, _, names in os.walk(root):
        for n in names:
            if n.endswith(".txt"):
                found.add(os.path.relpath(os.path.join(d, n), root)[:-4])
    return found


def unchecked(text):
    """Whether a printed file has a part that could not be printed."""
    return text.startswith(b"## FAILED") or b"\n## UNPRINTED " in text \
        or text.startswith(b"## UNPRINTED ")


def cmd_compare(args):
    base, new = listing(args.base), listing(args.new)
    bad = 0
    for m in sorted(base - new):
        print(f"only in base: {m}")
        bad += 1
    for m in sorted(new - base):
        print(f"only in new: {m}")
        bad += 1
    for m in sorted(base & new):
        with open(os.path.join(args.base, m + ".txt"), "rb") as f:
            a = f.read()
        with open(os.path.join(args.new, m + ".txt"), "rb") as f:
            b = f.read()
        if a != b:
            print(f"differs: {m}")
            bad += 1
        elif unchecked(a):
            print(f"unchecked: {m}")
            bad += 1
        else:
            for name in WEAK.findall(a.decode("utf-8", "replace")):
                print(f"body compared without Printing All: {name}")
    print(f"compared {len(base & new)} modules: {bad} differ, are missing "
          "or are unchecked")
    return 1 if bad else 0


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = p.add_subparsers(dest="cmd", required=True)
    pp = sub.add_parser("print")
    pp.add_argument("tree")
    pp.add_argument("out")
    pp.add_argument("--jobs", type=int, default=3)
    pp.add_argument("--batch", type=int, default=1,
                    help="modules a compile loads (default 1: each module "
                    "printed from a file that requires it alone)")
    pp.add_argument("--mem-max", default="3G",
                    help="memory cap of each compile, through systemd-run "
                    "(default 3G; 0 for none)")
    pp.add_argument("--only", nargs="+", metavar="DIR/FILE")
    pc = sub.add_parser("compare")
    pc.add_argument("base")
    pc.add_argument("new")
    args = p.parse_args(argv)
    if args.cmd == "print":
        if args.mem_max == "0":
            args.mem_max = None
        return cmd_print(args)
    return cmd_compare(args)


if __name__ == "__main__":
    sys.exit(main())
