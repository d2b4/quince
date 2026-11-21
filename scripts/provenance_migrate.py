#!/usr/bin/env python3
"""One-off migration (owner, 2026-11-20, evening): write each file's
ledger row into its header as a `Provenance:` paragraph, so that
scripts/ledger.py can generate the ledger's tables from the headers.

    python3 scripts/provenance_migrate.py          # count only
    python3 scripts/provenance_migrate.py --write  # edit the headers

A row of a source's ledger file gives `Provenance: <source>; module
<module>; commit <commit>; <lines> upstream lines; <kind>.`, the commit
being the one the source's ledger file pins; a row of an `Original-`
file gives `Provenance: original.` A note `[n]` in the module cell is
the rest of that cell (docs/sources/ledger.md, "Where a new row goes")
and is put back in the module; the other notes, and the parenthesised
notes after a port kind, are dropped, as the owner asked.
The paragraph goes just before the header's `License:` line. A file
that already has a `Provenance:` line is skipped.
"""
import collections
import os
import re
import subprocess
import sys
import textwrap

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILE_CELL = re.compile(r"`theories/[^`]+\.v`(, `theories/[^`]+\.v`)*")
NOTE_REF = re.compile(r"\s*\[\d+\]")
COMMIT = re.compile(r"`([0-9a-f]{40})`")
KINDS = ("mechanical", "adapted", "reproved", "original")


def cells(line):
    return [c.strip() for c in re.split(r"(?<!\\)\|", line)[1:-1]]


def notes(text):
    """The numbered notes under a ledger file's table, by number."""
    out, cur = {}, None
    for line in text.split("\n|")[-1].splitlines():
        m = re.match(r"^(\d+)\. (.*)", line)
        if m:
            cur = m.group(1)
            out[cur] = m.group(2).strip()
        elif cur is not None and line.startswith(" ") and line.strip():
            out[cur] += " " + line.strip()
        else:
            cur = None
    return out


def rows():
    """(file, provenance text) for every row of every ledger file."""
    out = subprocess.run(["git", "ls-files", "docs/sources/ledger/*.md"], cwd=ROOT,
                         capture_output=True, text=True, check=True).stdout.split()
    found, problems = [], []
    for md in out:
        stem = os.path.splitext(os.path.basename(md))[0]
        text = open(os.path.join(ROOT, md), encoding="utf-8").read()
        commits = COMMIT.findall(text.split("\n|", 1)[0])
        numbered = notes(text)
        if stem == "FormalML-MDP":  # its header points at FormalML's
            fm = open(os.path.join(ROOT, "docs/sources/ledger/FormalML.md"), encoding="utf-8").read()
            commits = COMMIT.findall(fm.split("\n|", 1)[0])
        for nr, line in enumerate(text.splitlines(), 1):
            if not line.startswith("|"):
                continue
            cs = cells(line)
            idx = next((i for i, c in enumerate(cs) if FILE_CELL.fullmatch(c)), None)
            if idx is None:
                continue
            files = re.findall(r"`([^`]+)`", cs[idx])
            if stem.startswith("Original"):
                prov = "original."
            else:
                if len(cs) != 4 or idx != 1 or len(commits) != 1:
                    problems.append(f"{md}:{nr}: unexpected row shape")
                    continue
                module = re.sub(r"\s*\[(\d+)\]", lambda m: " " + numbered[m.group(1)], cs[0]).strip()
                ups = NOTE_REF.sub("", cs[2]).strip()
                kind = cs[3].split()[0] if cs[3] else ""
                if kind not in KINDS or not module or not ups:
                    problems.append(f"{md}:{nr}: kind {kind!r}, module {module!r}, lines {ups!r}")
                    continue
                prov = f"{stem}; module {module}; commit {commits[0]}; {ups} upstream lines; {kind}."
            for f in files:
                found.append((f, prov))
    return found, problems


def paragraph(prov, indent):
    return textwrap.fill("Provenance: " + prov, width=78, initial_indent=indent,
                         subsequent_indent=indent, break_long_words=False,
                         break_on_hyphens=False)


def main():
    write = "--write" in sys.argv[1:]
    found, problems = rows()
    by_file = collections.defaultdict(list)
    for f, p in found:
        if p not in by_file[f]:
            by_file[f].append(p)
    tree = subprocess.run(["git", "ls-files", "theories/*.v"], cwd=ROOT,
                          capture_output=True, text=True, check=True).stdout.split()
    changed, skipped = 0, []
    for f in tree:
        if f not in by_file:
            skipped.append(f"{f}: no row")
            continue
        path = os.path.join(ROOT, f)
        lines = open(path, encoding="utf-8").read().split("\n")
        end = next((i for i, l in enumerate(lines) if "*)" in l), None)
        lic = next((i for i, l in enumerate(lines[:end + 1] if end is not None else [])
                    if l.lstrip().startswith("License:")), None)
        if lic is None:
            skipped.append(f"{f}: no License line in the header")
            continue
        if any("Provenance:" in l for l in lines[:end + 1]):
            skipped.append(f"{f}: has a Provenance line")
            continue
        indent = lines[lic][:len(lines[lic]) - len(lines[lic].lstrip())]
        block = []
        for p in by_file[f]:
            block += paragraph(p, indent).split("\n") + [""]
        lines[lic:lic] = block
        changed += 1
        if write:
            open(path, "w", encoding="utf-8").write("\n".join(lines))
    multi = sum(1 for f in by_file if len(by_file[f]) > 1)
    print(f"rows: {len(found)}; files with a row: {len(by_file)}; with several provenances: {multi}")
    print(f"files {'changed' if write else 'to change'}: {changed}; skipped: {len(skipped)}")
    for s in problems + skipped:
        print("  " + s)
    for f in sorted(by_file):
        if len(by_file[f]) > 1:
            print("  several:", f, by_file[f])


if __name__ == "__main__":
    main()
