#!/usr/bin/env python3
"""List declarations of theories/ with their statements, without proofs.

For each match one line: `file:line`, the kind (Lemma, Definition,
Instance, ...) and the statement, which starts with the name and stops
before `:=` or at the end of the sentence, with comments removed and
whitespace run together. Section variables (`Context`) are not shown;
the statement is as written inside its section. Use it instead of
reading a module's lines to learn its API. Standard library only.

Usage: decls.py PATTERN [--max N] [--root DIR]
  PATTERN is a module, as theories/A/B.v, A/B, A.B or Quince.A.B, to list
  every declaration of that file in order; otherwise a Python regular
  expression searched for in each declaration's name, across theories/.
  --max N prints at most N matches (default 60) and counts the rest.
  Exit status 1 when nothing matches.
"""

import glob
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_assumptions import strip_comments  # noqa: E402

KINDS = ("Lemma|Theorem|Corollary|Proposition|Fact|Remark|Definition|Fixpoint|CoFixpoint|Example"
         "|Instance|Class|Record|Structure|Inductive|CoInductive|Variant|Axiom|Parameter|Let")
DECL_RE = re.compile(
    r"^[ \t]*(?:#\[[^\]]*\][ \t]*)*"
    r"(?:(?:Local|Global|Polymorphic|Monomorphic|Program|Private|Cumulative|NonCumulative)[ \t]+)*"
    r"(" + KINDS + r")\b[ \t\n]*", re.M)
NAME_RE = re.compile(r"[A-Za-z_][\w']*")
MAX_STATEMENT = 400


def statement(text, i):
    """The statement starting at [i]: up to `:=` outside brackets, or to
    the end of the sentence, whitespace run together."""
    depth = 0
    j = i
    n = len(text)
    while j < n:
        c = text[j]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == "." and (j + 1 == n or text[j + 1].isspace()):
            break
        elif depth <= 0 and text.startswith(":=", j):
            break
        j += 1
    s = " ".join(text[i:j].split())
    return s if len(s) <= MAX_STATEMENT else s[:MAX_STATEMENT] + " ..."


def declarations(path):
    """(line, kind, name, statement) for each declaration in the file."""
    with open(path, errors="replace") as h:
        text = strip_comments(h.read())
    out = []
    for m in DECL_RE.finditer(text):
        kind = m.group(1)
        line = text.count("\n", 0, m.start(1)) + 1
        nm = NAME_RE.match(text, m.end())
        name = nm.group(0) if nm else "(anonymous)"
        out.append((line, kind, name, statement(text, m.end())))
    return out


def module_file(root, pattern):
    """The file under theories/ that [pattern] names as a module, or None."""
    p = pattern
    if p.endswith(".v"):
        p = p[:-2]
    if p.startswith("theories/"):
        p = p[len("theories/"):]
    if p.startswith("Quince."):
        p = p[len("Quince."):]
    p = p.replace(".", "/")
    f = os.path.join(root, "theories", p + ".v")
    return f if re.fullmatch(r"[\w/']+", p) and os.path.isfile(f) else None


def main(argv):
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    limit = 60
    args = list(argv)
    pattern = None
    while args:
        a = args.pop(0)
        if a == "--root":
            root = args.pop(0)
        elif a == "--max":
            limit = int(args.pop(0))
        elif pattern is None:
            pattern = a
        else:
            pattern = None
            break
    if pattern is None:
        print("usage: decls.py PATTERN [--max N] [--root DIR]", file=sys.stderr)
        return 2
    one = module_file(root, pattern)
    if one:
        files, name_re = [one], None
    else:
        files = sorted(glob.glob(os.path.join(root, "theories", "**", "*.v"), recursive=True))
        name_re = re.compile(pattern)
    shown = 0
    found = 0
    for f in files:
        rel = os.path.relpath(f, root)
        for line, kind, name, stmt in declarations(f):
            if name_re and not name_re.search(name):
                continue
            found += 1
            if shown < limit:
                print(f"{rel}:{line}  {kind}  {stmt}")
                shown += 1
    if found > shown:
        print(f"... {found - shown} more matches (--max)")
    return 0 if found else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
