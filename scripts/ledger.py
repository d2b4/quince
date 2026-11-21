#!/usr/bin/env python3
"""The source ledger's tables, generated from the headers (owner,
2026-11-20, evening: "The source ledger generated from the headers",
option (b), the notes dropped).

Each file under theories/ states where it came from in its header, in
one `Provenance:` paragraph per source it follows, just before its
`License:` line:

    Provenance: original.
    Provenance: <source>; module <module>; commit <commit>; <n> upstream lines; <kind>.

<source> names the ledger file docs/sources/ledger/<source>.md, <commit>
is the 40-digit commit the module was read at, <n> is `wc -l` of the
module there (several counts, comma-separated, for several modules), and
<kind> is mechanical, adapted or reproved
(docs/sources/ledger.md says what each means). An original file's row
goes in the Original- ledger file that docs/sources/ledger.md lists for
its top-level directory.

Each ledger file keeps its hand-written text above its table; the table
below it is generated, one row per file and provenance, sorted by file.

    python3 scripts/ledger.py           # check; exit 1 naming each stale ledger file
    python3 scripts/ledger.py --write   # rewrite the stale ledger files

`make verify` runs the check, through scripts/check_standards.py.
"""
import os
import re
import subprocess
import sys

INDEX = "docs/sources/ledger.md"
INDEX_ROW_RE = re.compile(r"^\| `ledger/(?P<stem>[\w-]+)\.md` \| (?P<what>.*) \|$")
PROV_RE = re.compile(
    r"^Provenance: (?:(?P<orig>original)\."
    r"|(?P<src>[\w-]+); module (?P<mod>.+); commit (?P<commit>[0-9a-f]{40}); "
    r"(?P<lines>[0-9][^;]*) upstream lines; (?P<kind>mechanical|adapted|reproved)\.)$")


def git_files(root, pattern):
    return subprocess.run(["git", "ls-files", pattern], cwd=root, capture_output=True,
                          text=True, check=True).stdout.split()


def header_provenances(lines):
    """The `Provenance:` paragraphs of a header, each joined to one line."""
    end = next((i for i, l in enumerate(lines) if "*)" in l), None)
    header = lines[:end + 1] if end is not None else []
    out, cur = [], None
    for line in header:
        s = line.strip()
        if s.startswith("(**"):
            s = s[3:].strip()
        stop = s.endswith("*)")
        if stop:
            s = s[:-2].strip()
        if s.startswith("Provenance:"):
            if cur is not None:
                out.append(cur)
            cur = s
        elif cur is not None and s and not s.startswith("License:"):
            cur += " " + s
        elif cur is not None:
            out.append(cur)
            cur = None
        if stop:
            break
    if cur is not None:
        out.append(cur)
    return out


def index_owners(root):
    """The ledger files the index lists, and the Original- file of each
    top-level directory."""
    listed, owner = set(), {}
    with open(os.path.join(root, INDEX), encoding="utf-8") as fh:
        for line in fh.read().splitlines():
            m = INDEX_ROW_RE.match(line)
            if not m:
                continue
            listed.add(m.group("stem"))
            if m.group("stem").startswith("Original-"):
                for item in re.findall(r"`([^`]+)`", m.group("what")):
                    owner[item.rstrip("/")] = m.group("stem")
    return listed, owner


def generate(root, files):
    """From [(path, lines)] of the files under theories/: the parsed
    provenances by file, the text each ledger file should have, and the
    errors found."""
    listed, owner = index_owners(root)
    provs, errors = {}, []
    rows = {}
    for f, lines in files:
        found = header_provenances(lines)
        if not found:
            errors.append(f"{f} header has no 'Provenance:' line (scripts/ledger.py says its form)")
            continue
        provs[f] = []
        for p in found:
            m = PROV_RE.match(p)
            if not m:
                errors.append(f"{f} has a Provenance line not of the form scripts/ledger.py gives: {p[:80]}")
                continue
            provs[f].append(m)
            if m.group("orig"):
                top = f.split("/")[1]
                stem = owner.get(top)
                if stem is None:
                    errors.append(f"{f} is original, and {INDEX} lists no Original- file for {top}")
                    continue
                rows.setdefault(stem, []).append((f, f"| `{f}` |"))
            else:
                stem = m.group("src")
                if stem not in listed or stem.startswith("Original"):
                    errors.append(f"{f} names source {stem}, which {INDEX} does not list")
                    continue
                rows.setdefault(stem, []).append(
                    (f, f"| {re.sub(r'(?<!\\)[|]', r'\\|', m.group('mod'))} | `{f}` | "
                        f"{m.group('lines')} | {m.group('kind')} |"))
    texts = {}
    for stem in sorted(listed):
        md = f"docs/sources/ledger/{stem}.md"
        path = os.path.join(root, md)
        if not os.path.isfile(path):
            continue
        with open(path, encoding="utf-8") as fh:
            old = fh.read().split("\n")
        start = next((i for i, l in enumerate(old) if l.startswith("|")), None)
        if start is None and stem not in rows:
            continue  # prose only, as Original.md
        pre = old[:start] if start is not None else old + [""]
        if stem.startswith("Original"):
            head = ["| Quince file |", "| --- |"]
        else:
            first = (old[start].split("|")[1].strip() if start is not None else "")
            head = [f"| {first or stem + ' module'} | Quince file | Upstream lines | Port kind |",
                    "| --- | --- | --- | --- |"]
        body = [r for _, r in sorted(rows.get(stem, []))]
        texts[md] = "\n".join(pre + head + body) + "\n"
    return provs, texts, errors


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    write = "--write" in sys.argv[1:]
    files = []
    for f in git_files(root, "theories/*.v"):
        with open(os.path.join(root, f), encoding="utf-8") as fh:
            files.append((f, fh.read().split("\n")))
    _, texts, errors = generate(root, files)
    for e in errors:
        print("ledger: " + e)
    stale = []
    for md, text in texts.items():
        with open(os.path.join(root, md), encoding="utf-8") as fh:
            if fh.read() == text:
                continue
        stale.append(md)
        if write:
            with open(os.path.join(root, md), "w", encoding="utf-8") as fh:
                fh.write(text)
    for md in stale:
        print(f"ledger: {md} {'rewritten' if write else 'differs from the headers; run python3 scripts/ledger.py --write'}")
    return 1 if errors or (stale and not write) else 0


if __name__ == "__main__":
    sys.exit(main())
