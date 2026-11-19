#!/usr/bin/env python3
"""Count the theorems that use excluded middle by the kind of their
conclusion (owner's addendum of 2026-11-18, "stable goals before
rewrites", docs/process/decisions.md; the plan in
docs/plans/reals-constructive-route.md).

A conclusion that is stable (`~~G -> G`) may be proved by case
splitting on `P + ~P` without excluded middle; the reals' `=` is
stable (the order is tight), their `≤` would be under a stable
definition, and a negation always is. The script reads the assumption
audit's output (run `make verify` first), takes every audited
`Theorem` that reaches `ExcludedMiddle.LEM`, prints each one's type
with `Check` under `Unset Printing Notations` and `Set Printing
Implicit`, in shards loaded one after another as the audit's are, and
sorts it by the head of its conclusion: below every `forall` (which
also gives the hypotheses of an arrow), a product or an `iff` taken
apart into its sides.

Kinds: `eq R` (paths in the reals), `le R`, `neg` (ends in `Empty`)
are stable today or with a stable `Rle`; `eq fun R` (paths between
functions into the reals) is stable with funext; `lt R`, `sum`
(a disjunction), `exists` (a sigma type or a truncation) are positive;
`eq other`, and `other` with its head, are counted for reading. A
product or `iff` is stable when each side is, and is counted under its
first positive or unknown side otherwise.

With --divisors (piece 3 of the plan, division by an apart element):
every division `@Operations.inv Dedekind.R (@Dedekind.R_inv lem ua) d`
in the statements that apply `R_inv`, sorted by whether its divisor `d`
is evidently positive: `1`, `INR (S _)`, and sums, products and powers
built from them (with `0` and `INR _` as non-negative summands and
factors), which an inverse of a positive element covers with no
excluded middle. It counts the theorems that divide only by such
divisors, and lists those whose statement names no other classical
definition.

Usage: lem_conclusions.py [ROOT]   (prints the counts; with --list,
                                    each theorem and its kind; with
                                    --heads, the classical definitions
                                    statements apply; with --divisors,
                                    the divisions)
Standard library only.
"""

import collections
import os
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_assumptions as audit  # noqa: E402

HEADER = """\
Unset Printing Notations.
Set Printing Implicit.
Set Printing Width 1000000.
"""

STABLE = {"eq R", "le R", "neg", "eq fun R"}
REAL = "Dedekind.R"
EXISTS_HEADS = {"sig", "sigT", "Overture.sig", "Trunc.Trunc", "Basics.Trunc.Trunc",
                "Trunc.merely", "Overture.Trunc", "Specif.sig", "Specif.sigT"}
MERELY_HEADS = {"Core.merely", "Trunc.merely", "Core.Tr", "Trunc.Tr"}


def split_top(text):
    """The top-level words of text: parenthesised groups kept whole."""
    words, depth, cur = [], 0, []
    for ch in text:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == " " and depth == 0:
            if cur:
                words.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if cur:
        words.append("".join(cur))
    return words


def unparen(text):
    """text without parentheses that wrap all of it."""
    text = text.strip()
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        for i, ch in enumerate(text):
            depth += ch == "("
            depth -= ch == ")"
            if depth == 0 and i < len(text) - 1:
                return text
        text = text[1:-1].strip()
    return text


def conclusion(ty):
    """The type below every top-level forall of ty."""
    ty = unparen(ty)
    while ty.startswith("forall "):
        depth = 0
        for i, ch in enumerate(ty):
            depth += ch == "("
            depth -= ch == ")"
            if ch == "," and depth == 0:
                ty = unparen(ty[i + 1:])
                break
        else:
            return ty
    return ty


def kind(ty):
    """The kind of ty's conclusion, as the module docstring lists them."""
    concl = conclusion(ty)
    words = split_top(concl)
    if not words:
        return "other ?"
    head = words[0].lstrip("@")
    args = words[1:]
    if head == "Overture.paths" and args:
        typ = unparen(args[0])
        if typ == REAL:
            return "eq R"
        if typ.startswith("forall ") and conclusion(typ) == REAL:
            return "eq fun R"
        return "eq other"
    if head in ("Operations.le", "Operations.lt") and args:
        rel = "le" if head.endswith("le") else "lt"
        return f"{rel} R" if unparen(args[0]) == REAL else f"{rel} other"
    if head == "Trunc.trunctype_type" and len(args) >= 2:
        inner = split_top(unparen(args[1]))
        if inner and inner[0].lstrip("@") in MERELY_HEADS:
            return "exists"
        return "other member"
    if head == "Overture.Empty":
        return "neg"
    if head in ("sum", "Datatypes.sum", "Overture.sum"):
        return "sum"
    if head in EXISTS_HEADS:
        return "exists"
    if head in ("prod", "Datatypes.prod", "Overture.prod", "iff", "Iff.iff") and len(args) >= 2:
        sides = args[-2:]
        kinds = [kind(unparen(s)) for s in sides]
        unstable = [k for k in kinds if k not in STABLE]
        return unstable[0] if unstable else kinds[0]
    return f"other {head}"


LEM_BINDER = re.compile(r"\(([\w' ]+) : ExcludedMiddle\.ExcludedMiddle\)")


def in_statement(ty):
    """Whether ty uses its excluded-middle binder: a classical definition
    applied in the statement shows it as an argument (Printing
    Implicit); an anonymous binder `_` is never used."""
    names = [n for m in LEM_BINDER.finditer(ty) for n in m.group(1).split() if n != "_"]
    rest = LEM_BINDER.sub("", ty)
    return any(re.search(rf"(?<![\w.']){re.escape(n)}(?![\w'])", rest) for n in names)


def lem_heads(ty):
    """The constants ty applies to its excluded-middle binder: the
    classical definitions its statement names directly."""
    names = [n for m in LEM_BINDER.finditer(ty) for n in m.group(1).split() if n != "_"]
    return {m.group(1) for n in names
            for m in re.finditer(rf"@([\w.']+)((?: [\w.']+)*?) {re.escape(n)}(?![\w'])", ty)
            if not m.group(2)}


DIVISION = "@Operations.inv Dedekind.R (@Dedekind.R_inv "
INV_HEAD = "Dedekind.R_inv"


def first_term(text):
    """The first term of text: a parenthesised group, or a word."""
    text = text.lstrip()
    if text.startswith("("):
        depth = 0
        for i, ch in enumerate(text):
            depth += ch == "("
            depth -= ch == ")"
            if depth == 0:
                return text[:i + 1]
        return text
    m = re.match(r"[^\s()]+", text)
    return m.group(0) if m else ""


def divisors(ty):
    """The divisors of ty: the term after each `R_inv` division."""
    return [first_term(ty[ty.index(")", m.end()) + 1:])
            for m in re.finditer(re.escape(DIVISION), ty)]


def evident_sign(term):
    """'pos' or 'nonneg' when term is evidently so by its shape (the
    module docstring, --divisors), else None."""
    words = split_top(unparen(term))
    if not words:
        return None
    head = words[0].lstrip("@")
    if head == "Operations.one":
        return "pos"
    if head == "Operations.zero":
        return "nonneg"
    if head == "Dedekind.INR":
        arg = split_top(unparen(words[1])) if len(words) > 1 else []
        return "pos" if arg and arg[0].lstrip("@") in ("Overture.S", "S") else "nonneg"
    if head in ("Operations.plus", "Operations.mult") and len(words) == 5:
        signs = [evident_sign(words[3]), evident_sign(words[4])]
        if None in signs:
            return None
        if head == "Operations.plus":
            return "pos" if "pos" in signs else "nonneg"
        return "pos" if signs == ["pos", "pos"] else "nonneg"
    if head == "Pow.pow" and len(words) == 3:
        return evident_sign(words[1])
    return None


def divisor_summary(names, types):
    """Lines counting the divisions of the statements that apply
    `R_inv`, and naming the theorems freed by an inverse of a positive
    element alone."""
    with_inv = [(n, t) for n, t in zip(names, types) if INV_HEAD in lem_heads(t)]
    total = positive = 0
    only_pos, alone = [], []
    for n, t in with_inv:
        ds = divisors(t)
        pos = [evident_sign(d) == "pos" for d in ds]
        total += len(ds)
        positive += sum(pos)
        if ds and all(pos):
            only_pos.append(n)
            if lem_heads(t) == {INV_HEAD}:
                alone.append(n)
    lines = [f"lem_conclusions: {len(with_inv)} statements apply {INV_HEAD}; {total} divisions, "
             f"{positive} by an evidently positive divisor",
             f"  theorems dividing only by such divisors: {len(only_pos)}, "
             f"{len(alone)} of them naming no other classical definition:"]
    lines.extend(f"    {n}" for n in alone)
    return lines


def check_text(modules):
    parts = [HEADER]
    for module, names in modules:
        parts.append(f"From Quince Require {module}.\n")
        parts.extend(f"Check @Quince.{module}.{n}.\n" for n in names)
    return "".join(parts)


def parse_types(output):
    """The types printed by successive Check commands, each joined onto
    one line: a type starts on a line beginning `     : ` and runs to
    the line before the next one's name (a `match` prints over several
    lines whatever the width)."""
    lines = output.splitlines()
    starts = [i for i, line in enumerate(lines) if line.startswith("     : ")]
    types = []
    for k, i in enumerate(starts):
        end = starts[k + 1] - 1 if k + 1 < len(starts) else len(lines)
        types.append(" ".join(line.strip() for line in [lines[i][7:]] + lines[i + 1:end]))
    return types


def lem_theorems(root):
    """[(module, [theorem names])] of the audited theorems that reach
    ExcludedMiddle.LEM, in file order."""
    modules = audit.theorems_of(os.path.join(root, "theories"))
    with open(os.path.join(root, "_build", "default", audit.AUDIT_OUT), encoding="utf-8") as h:
        blocks = audit.parse_output(h.read())
    flat = [(m, n) for m, names in modules for n in names]
    if len(flat) != len(blocks):
        sys.exit("lem_conclusions: the audit output is stale; run make verify first")
    keep = collections.OrderedDict()
    for (m, n), b in zip(flat, blocks):
        if audit.LEM_AXIOM in b:
            keep.setdefault(m, []).append(n)
    return list(keep.items())


def run_checks(root, modules):
    types = []
    switch = os.environ.get("OPAM_SWITCH", root)
    with tempfile.TemporaryDirectory() as d:
        for i, part in enumerate(audit.shards(modules)):
            path = os.path.join(d, f"Check{i}.v")
            with open(path, "w", encoding="utf-8") as h:
                h.write(check_text(part))
            cmd = ["opam", "exec", f"--switch={switch}", "--", "rocq", "repl", "-q", "-batch",
                   "-noinit", "-indices-matter",
                   "-R", os.path.join(root, "_build", "default", "theories"), "Quince", "-l", path]
            out = subprocess.run(cmd, cwd=d, check=True, capture_output=True, text=True).stdout
            types.extend(parse_types(out))
    return types


def main(argv):
    listing = "--list" in argv
    argv = [a for a in argv if a not in ("--list", "--heads", "--divisors")]
    root = os.path.abspath(argv[0] if argv else os.path.join(os.path.dirname(__file__), ".."))
    modules = lem_theorems(root)
    names = [f"{m}.{n}" for m, ns in modules for n in ns]
    types = run_checks(root, modules)
    if len(types) != len(names):
        sys.exit(f"lem_conclusions: {len(types)} types for {len(names)} theorems")
    kinds = [kind(t) for t in types]
    stated = [in_statement(t) for t in types]
    if "--heads" in sys.argv:
        heads = collections.Counter(h for t in types for h in lem_heads(t))
        print(f"lem_conclusions: the classical definitions statements apply, by theorems")
        for h, v in heads.most_common(40):
            print(f"  {h}: {v}")
        return 0
    if "--divisors" in sys.argv:
        print("\n".join(divisor_summary(names, types)))
        return 0
    if listing:
        for n, k, st in zip(names, kinds, stated):
            print(f"{k}\t{'statement' if st else 'proof'}\t{n}")
        return 0
    print("\n".join(summary(kinds, stated)))
    return 0


def summary(kinds, stated, top=20):
    """Lines counting the kinds, each split into the theorems whose
    statement uses excluded middle and those whose proof alone does;
    the `other` kinds past the first top in one line."""
    counts = collections.Counter(kinds)
    in_stmt = collections.Counter(k for k, st in zip(kinds, stated) if st)
    stable = [k for k in kinds if k in STABLE]
    stable_proof = sum(1 for k, st in zip(kinds, stated) if k in STABLE and not st)
    lines = [f"lem_conclusions: {len(kinds)} theorems use excluded middle; {len(stable)} conclude "
             f"a stable kind ({', '.join(sorted(STABLE))}), {stable_proof} of them with a "
             f"statement that does not use it",
             "  kind: theorems (statement uses it / proof only)"]
    shown = [k for k, _ in counts.most_common() if not k.startswith("other ")]
    others = [k for k, _ in counts.most_common() if k.startswith("other ")]
    for k in shown + others[:top]:
        lines.append(f"  {k}: {counts[k]} ({in_stmt[k]} / {counts[k] - in_stmt[k]})")
    rest = others[top:]
    if rest:
        n = sum(counts[k] for k in rest)
        m = sum(in_stmt[k] for k in rest)
        lines.append(f"  other, {len(rest)} more heads: {n} ({m} / {n - m})")
    return lines


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
