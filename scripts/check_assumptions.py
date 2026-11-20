#!/usr/bin/env python3
"""The assumption audit (standards: proofs.md, "Axioms").

Every `Theorem`, `Corollary` and `Proposition` declared in theories/
(each called a theorem below) is audited, one shard per
top-level directory of theories/ (owner, 2026-11-18: a timeout keeps the
shards that finished, and a new file shifts no boundary). For each
directory D that declares a Theorem, audit/dune.inc, which this script
generates (--dune) and checks, has two rules. The first (this script
with --generate) writes audit/AssumptionsD.v, one `Print Assumptions`
for each Theorem of D in file order, and audit/AssumptionsD.deps, the
`.vo` files those modules require, directly or not, as dune resolved
the imports in theories/.Quince.theory.d. The second loads the first
against the compiled theories by `rocq repl`, in dune's sandbox (user
rules are sandboxed from dune 3.23, and cannot opt out), and writes
audit/AssumptionsD.out. Its dependencies are the files the `.deps` file
lists, so a change reruns only the shards that load the changed file.
The shards are built one at a time (`-j1`, and a shared lock): one repl
over the whole library peaked near 5.9 GB, over the 6 GB cap of a capped
session (2026-10-30), and the largest directory shard, TypeTheory, at
1.4 GB in 52 s; the 28 shards took 230 s in all (2026-11-20). The check builds the outputs and fails
when an audited theorem rests on an assumption that
audit/allowed-axioms.txt does not list: an `Admitted` reached, or an
axiom outside the trust base. The allowlist changes only when the trust
base does, so its diff is the one to review. Each run prints, without
recording it, how many theorems rest on each axiom group and how many
on none.

It also fails a theorem that takes excluded middle without using it:
one whose assumptions name `ExcludedMiddle.ExcludedMiddle` (the class,
bound as a hypothesis) but not `ExcludedMiddle.LEM` (the axiom an
instance gives), unless audit/lem-exceptions.txt lists it with the
reason it needs the binder (owner, 2026-11-18, docs/process/decisions.md,
item 3 of the split request). `Print Assumptions` follows the proof
term, not the statement, so a theorem whose statement names a
definition that uses excluded middle, and whose proof does not, is a
genuine exception. An entry that names no such theorem fails as well,
so the list does not outlive its reasons.

A failure is printed to stderr as "assumptions: ..."; with none the
last line, on stdout, counts the theorems checked. Standard library
only.

Usage: check_assumptions.py [ROOT]
       check_assumptions.py --generate THEORIES D   (D's audit and .deps files,
                                                     in the current directory)
       check_assumptions.py --dune [ROOT]           (audit/dune.inc, on stdout)
"""

import os
import re
import subprocess
import sys

import importers

DUNE_INC = os.path.join("audit", "dune.inc")
ALLOWED = os.path.join("audit", "allowed-axioms.txt")
LEM_EXCEPTIONS = os.path.join("audit", "lem-exceptions.txt")

# The class a theorem takes excluded middle as, and the axiom that using
# an instance of it reaches.
LEM_CLASS = "ExcludedMiddle.ExcludedMiddle"
LEM_AXIOM = "ExcludedMiddle.LEM"

# Axioms that travel together; the summary counts the theorems resting
# on any member of each group. Names are as Print Assumptions
# prints them, qualified only as far as the loaded library needs.
# The reals' ten axioms ("reals", "completeness") left on 2026-11-18,
# when R became the Dedekind cuts.
GROUPS = [
    ("funext", ["Overture.Funext", "Overture.isequiv_apD10"]),
    ("univalence", ["Universe.Univalence", "Universe.isequiv_equiv_path",
                    "Universe.Univalence_implies_Funext"]),
    ("lem", ["ExcludedMiddle.ExcludedMiddle", "ExcludedMiddle.LEM"]),
    ("resizing", ["Overture.PropResizing", "Overture.issmall_hprop"]),
    ("trunc", ["Core.Trunc.istrunc_truncation"]),
    ("quotient", ["GraphQuotient.GraphQuotient.gqglue",
                  "GraphQuotient.GraphQuotient.GraphQuotient_ind_beta_gqglue"]),
]

AUDIT_HEADER = """\
(** One shard of the assumption audit: one [Print Assumptions] for every
    [Theorem] of one directory of [theories/], in file order. Generated
    in the build by [scripts/check_assumptions.py --generate]; never
    committed. *)
"""

# The declarations audited: a result stated as a Theorem, Corollary or
# Proposition (review of 2026-11-18; a Lemma is a step towards one).
THEOREM_RE = re.compile(r"^[ \t]*(?:Theorem|Corollary|Proposition)[ \t\n]+([A-Za-z_][\w']*)", re.M)
AXIOM_LINE_RE = re.compile(r"^(\S+) :(?: |$)")


def strip_comments(text):
    """The text with every (* ... *) comment, nested ones included,
    replaced by spaces (newlines kept), and strings left alone."""
    out = []
    depth = 0
    i = 0
    n = len(text)
    in_string = False
    while i < n:
        c = text[i]
        if depth == 0 and c == '"':
            in_string = not in_string
            out.append(c)
            i += 1
        elif not in_string and text.startswith("(*", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth > 0 and text.startswith("*)", i):
            depth -= 1
            out.append("  ")
            i += 2
        else:
            out.append(c if depth == 0 or c == "\n" else " ")
            i += 1
    return "".join(out)


def theorems_of(theories, sub=None):
    """[(module, [theorem names])] for the files under the directory
    theories (under its subdirectory sub, if given) that declare a
    Theorem, sorted by path."""
    found = []
    for d, _, names in os.walk(os.path.join(theories, sub) if sub else theories):
        for name in names:
            if not name.endswith(".v"):
                continue
            path = os.path.join(d, name)
            with open(path, encoding="utf-8") as h:
                names_here = THEOREM_RE.findall(strip_comments(h.read()))
            if names_here:
                rel = os.path.relpath(path, theories)
                found.append((rel[:-2].replace(os.sep, "."), names_here))
    return sorted(found)


def audit_text(modules):
    parts = [AUDIT_HEADER]
    for module, names in modules:
        parts.append(f"\nFrom Quince Require {module}.\n")
        parts.extend(f"Print Assumptions Quince.{module}.{n}.\n" for n in names)
    return "".join(parts)


def shards(modules):
    """[(D, modules)]: the (module, theorem names) pairs grouped by the
    module's top-level directory D, in order, so that the outputs read
    in turn follow file order."""
    groups = {}
    for module, names in modules:
        groups.setdefault(module.partition(".")[0], []).append((module, names))
    return list(groups.items())


def required_vo(theory_deps, modules):
    """The `.vo` files, as paths from audit/, that loading the modules
    reads from theories/: their own and every one they require, directly
    or not, sorted."""
    direct = importers.parse_deps(theory_deps)
    found = {m.replace(".", "/") for m in modules}
    todo = list(found)
    while todo:
        for dep in direct.get(todo.pop(), ()):
            if dep not in found:
                found.add(dep)
                todo.append(dep)
    return [f"../theories/{p}.vo" for p in sorted(found)]


def out_path(key):
    return os.path.join("audit", f"Assumptions{key}.out")


def dune_inc(keys):
    """The text of audit/dune.inc: the two rules of each shard."""
    parts = [";; Generated by scripts/check_assumptions.py --dune, which checks it;\n"
             ";; do not edit. One shard of the assumption audit per directory.\n"]
    for k in keys:
        parts.append(f"""
(rule
 (targets Assumptions{k}.v Assumptions{k}.deps)
 (deps
  %{{workspace_root}}/scripts/check_assumptions.py
  %{{workspace_root}}/scripts/importers.py
  %{{workspace_root}}/theories/.Quince.theory.d
  (glob_files_rec %{{workspace_root}}/theories/{k}/*.v))
 (action
  (run python3 %{{workspace_root}}/scripts/check_assumptions.py --generate %{{workspace_root}}/theories {k})))

(rule
 (target Assumptions{k}.out)
 (deps
  Assumptions{k}.v
  %{{read-lines:Assumptions{k}.deps}})
 (locks audit)
 (action
  (with-stdout-to
   %{{target}}
   (run rocq repl -q -batch -noinit -indices-matter -R %{{workspace_root}}/theories Quince -l Assumptions{k}.v))))
""")
    return "".join(parts)


def parse_output(text):
    """The assumption sets printed by successive Print Assumptions
    commands."""
    blocks = []
    for line in text.splitlines():
        if line in ("Closed under the global context", "Axioms:"):
            blocks.append(set())
        elif blocks:
            m = AXIOM_LINE_RE.match(line)
            if m:
                blocks[-1].add(m.group(1))
    return blocks


def read_allowed(root):
    with open(os.path.join(root, ALLOWED), encoding="utf-8") as h:
        return {line.split()[0] for line in h if line.strip() and not line.startswith("#")}


def parse_lem_exceptions(text):
    """({theorem: reason}, [failure messages]) from the text of
    audit/lem-exceptions.txt: one theorem per line, fully qualified,
    then its reason; `#` begins a comment line."""
    exceptions, failures = {}, []
    for line in text.splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        name, _, reason = line.strip().partition(" ")
        if not reason.strip():
            failures.append(f"assumptions: {LEM_EXCEPTIONS} lists {name} without a reason")
        exceptions[name] = reason.strip()
    return exceptions, failures


def read_lem_exceptions(root):
    with open(os.path.join(root, LEM_EXCEPTIONS), encoding="utf-8") as h:
        return parse_lem_exceptions(h.read())


def lem_unused(theorems, blocks):
    """The theorems that take excluded middle and never use it."""
    return [t for t, b in zip(theorems, blocks) if LEM_CLASS in b and LEM_AXIOM not in b]


def check_lem(theorems, blocks, exceptions):
    """The failure messages: a theorem taking excluded middle without
    using it that the exceptions do not list, and an exception naming
    no such theorem."""
    unused = lem_unused(theorems, blocks)
    failures = [f"assumptions: {t} takes ExcludedMiddle but its proof never uses it "
                f"(no {LEM_AXIOM}); drop the binder, or list it in {LEM_EXCEPTIONS} "
                f"with the reason it needs it"
                for t in unused if t not in exceptions]
    failures += [f"assumptions: {LEM_EXCEPTIONS} lists {t}, which is no theorem taking "
                 f"ExcludedMiddle without using it; remove the entry"
                 for t in sorted(set(exceptions) - set(unused))]
    return failures


def summary(blocks):
    """Lines counting the theorems that rest on some member of each
    group, on each name in no group, and on nothing."""
    counts = {}
    grouped = set()
    for word, members in GROUPS:
        counts[word] = sum(1 for b in blocks if b & set(members))
        grouped |= set(members)
    for b in blocks:
        for name in b - grouped:
            counts[name] = counts.get(name, 0) + 1
    lines = [f"  {w}: {n}" for w, n in counts.items() if n]
    lines.append(f"  none: {sum(1 for b in blocks if not b)}")
    return lines


def check(theorems, blocks, allowed):
    """The failure messages: a theorem resting on a name not allowed."""
    return [f"assumptions: {t} rests on {', '.join(sorted(b - allowed))}, "
            f"which {ALLOWED} does not allow"
            for t, b in zip(theorems, blocks) if b - allowed]


def run_dune(root, args):
    cmd = ["dune"] + args
    switch = os.environ.get("OPAM_SWITCH", root)
    if os.path.isdir(os.path.join(switch, "_opam")):
        cmd = ["opam", "exec", f"--switch={switch}", "--"] + cmd
    subprocess.run(cmd, cwd=root, check=True)


def read_output(root, keys):
    """The shards' outputs, read in turn."""
    parts = []
    for k in keys:
        with open(os.path.join(root, "_build", "default", out_path(k)), encoding="utf-8") as h:
            parts.append(h.read())
    return "".join(parts)


def build_output(root, keys):
    """The shards built one at a time, and their outputs read in turn.
    A shard that finished is kept if a later one is stopped."""
    run_dune(root, ["build", "-j1"] + [out_path(k) for k in keys])
    return read_output(root, keys)


def check_shards(root, modules):
    """The failure messages: a theorem with no shard, and an
    audit/dune.inc that is not the one --dune generates."""
    failures = [f"assumptions: theories/{m.replace('.', '/')}.v declares a Theorem but is "
                f"in no directory, so no audit shard takes it; move it into one"
                for m, _ in modules if "." not in m]
    with open(os.path.join(root, DUNE_INC), encoding="utf-8") as h:
        if h.read() != dune_inc([k for k, _ in shards(m for m in modules if "." in m[0])]):
            failures.append(f"assumptions: {DUNE_INC} does not name the directories that "
                            f"declare a Theorem; run python3 scripts/check_assumptions.py "
                            f"--dune > {DUNE_INC}")
    return failures


def main(argv):
    if argv[:1] == ["--generate"]:
        theories, key = argv[1], argv[2]
        modules = theorems_of(theories, key)
        with open(f"Assumptions{key}.v", "w", encoding="utf-8") as h:
            h.write(audit_text(modules))
        with open(os.path.join(theories, os.path.basename(importers.DEPS_FILE)), encoding="utf-8") as h:
            vo = required_vo(h.read(), [m for m, _ in modules])
        with open(f"Assumptions{key}.deps", "w", encoding="utf-8") as h:
            h.write("".join(f"{v}\n" for v in vo))
        return 0
    write_dune = argv[:1] == ["--dune"]
    if write_dune:
        argv = argv[1:]
    root = os.path.abspath(argv[0] if argv else os.path.join(os.path.dirname(__file__), ".."))
    modules = theorems_of(os.path.join(root, "theories"))
    keys = [k for k, _ in shards(m for m in modules if "." in m[0])]
    if write_dune:
        sys.stdout.write(dune_inc(keys))
        return 0
    failures = check_shards(root, modules)
    for f in failures:
        print(f, file=sys.stderr)
    if failures:
        return 1
    theorems = [f"Quince.{m}.{n}" for m, names in modules for n in names]
    blocks = parse_output(build_output(root, keys))
    if len(blocks) != len(theorems):
        print(f"assumptions: the audit outputs have {len(blocks)} results for "
              f"{len(theorems)} theorems", file=sys.stderr)
        return 1
    print("assumptions: theorems resting on each axiom group")
    print("\n".join(summary(blocks)))
    failures = check(theorems, blocks, read_allowed(root))
    exceptions, exception_failures = read_lem_exceptions(root)
    failures += exception_failures + check_lem(theorems, blocks, exceptions)
    print(f"  ExcludedMiddle taken but unused: {len(lem_unused(theorems, blocks))}"
          f" ({len(exceptions)} listed in {LEM_EXCEPTIONS})")
    for f in failures:
        print(f, file=sys.stderr)
    if failures:
        return 1
    print(f"assumptions: {len(theorems)} theorems rest only on axioms {ALLOWED} allows,"
          f" and each that takes ExcludedMiddle uses it or is listed in {LEM_EXCEPTIONS}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
