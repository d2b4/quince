#!/usr/bin/env python3
"""The assumption audit (standards: proofs.md, "Axioms").

Every `Theorem` declared in theories/ is audited. audit/dune generates
audit/Assumptions.v in the build, one `Print Assumptions` for each
Theorem in file order (this script with --generate), and loads it
against the compiled theories. The check builds the output and fails
when an audited theorem rests on an assumption that
audit/allowed-axioms.txt does not list: an `Admitted` reached, or an
axiom outside the trust base. The allowlist changes only when the trust
base does, so its diff is the one to review. Each run prints, without
recording it, how many theorems rest on each axiom group and how many
on none.

A failure is printed to stderr as "assumptions: ..."; with none the
last line, on stdout, counts the theorems checked. Standard library
only.

Usage: check_assumptions.py [ROOT]
       check_assumptions.py --generate THEORIES   (the audit file, on stdout)
"""

import os
import re
import subprocess
import sys

AUDIT_OUT = os.path.join("audit", "Assumptions.out")
ALLOWED = os.path.join("audit", "allowed-axioms.txt")

# Axioms that travel together; the summary counts the theorems resting
# on any member of each group. Names are as Print Assumptions
# prints them, qualified only as far as the loaded library needs.
GROUPS = [
    ("reals", ["Axioms.R", "Axioms.R0", "Axioms.R1", "Axioms.Rplus", "Axioms.Rmult",
               "Axioms.Ropp", "Axioms.Rinv", "Axioms.Rlt", "Axioms.R_archimedean_field"]),
    ("completeness", ["Completeness.completeness"]),
    ("exp", ["Exp.exp", "Exp.exp_0", "Exp.exp_plus", "Exp.exp_ineq1_le"]),
    ("ln", ["Ln.ln", "Ln.exp_ln"]),
    ("funext", ["Overture.Funext", "Overture.isequiv_apD10"]),
    ("univalence", ["Universe.Univalence", "Universe.isequiv_equiv_path",
                    "Universe.Univalence_implies_Funext"]),
    ("lem", ["ExcludedMiddle.ExcludedMiddle", "ExcludedMiddle.LEM"]),
    ("resizing", ["Overture.PropResizing", "Overture.issmall_hprop"]),
    ("trunc", ["Core.Trunc.istrunc_truncation"]),
    ("quotient", ["GraphQuotient.GraphQuotient.gqglue"]),
]

AUDIT_HEADER = """\
(** The assumption audit: one [Print Assumptions] for every [Theorem]
    of [theories/], in file order. Generated in the build by
    [scripts/check_assumptions.py --generate]; never committed. *)
"""

THEOREM_RE = re.compile(r"^[ \t]*Theorem[ \t\n]+([A-Za-z_][\w']*)", re.M)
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


def theorems_of(theories):
    """[(module, [theorem names])] for the files under the directory
    theories that declare a Theorem, sorted by path."""
    found = []
    for d, _, names in os.walk(theories):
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


def build_output(root):
    cmd = ["dune", "build", "-j1", AUDIT_OUT]
    switch = os.environ.get("OPAM_SWITCH", root)
    if os.path.isdir(os.path.join(switch, "_opam")):
        cmd = ["opam", "exec", f"--switch={switch}", "--"] + cmd
    subprocess.run(cmd, cwd=root, check=True)
    with open(os.path.join(root, "_build", "default", AUDIT_OUT), encoding="utf-8") as h:
        return h.read()


def main(argv):
    if argv[:1] == ["--generate"]:
        sys.stdout.write(audit_text(theorems_of(argv[1])))
        return 0
    root = os.path.abspath(argv[0] if argv else os.path.join(os.path.dirname(__file__), ".."))
    modules = theorems_of(os.path.join(root, "theories"))
    theorems = [f"Quince.{m}.{n}" for m, names in modules for n in names]
    blocks = parse_output(build_output(root))
    if len(blocks) != len(theorems):
        print(f"assumptions: {AUDIT_OUT} has {len(blocks)} results for {len(theorems)} theorems",
              file=sys.stderr)
        return 1
    print("assumptions: theorems resting on each axiom group")
    print("\n".join(summary(blocks)))
    failures = check(theorems, blocks, read_allowed(root))
    for f in failures:
        print(f, file=sys.stderr)
    if failures:
        return 1
    print(f"assumptions: {len(theorems)} theorems rest only on axioms {ALLOWED} allows")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
