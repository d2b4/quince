#!/usr/bin/env python3
"""Remove a file's `Section Classical` block and bind `lem` and `ua` where
the block gave them (owner's decisions of 2026-11-19 (evening), "mechanical
refactors", and 2026-11-19 (night), "inner sections bind the hypotheses
themselves", in docs/process/decisions.md).

Steps, each over files under theories/:

  snapshot  Before the edit, with the build current: read `About` of every
            declaration in each file's block from the built library (through
            the rocq-search skill) and save, per name, its implicit binders,
            its explicit arguments in order, the tokens of its statement, and
            whether it takes `lem` and `ua`.
  rewrite   Delete the block's comment, `Section Classical.`, its `Context`
            and `End Classical.`, and put `` `{lem : ExcludedMiddle} ``
            and `` `{ua : Univalence} `` after the name of each declaration
            whose snapshot shows it took them.
  from-log  Given a build log: for each error inside the `Context` of an inner
            section, bind `lem` and `ua` at the start of that section's first
            `Context` and take them off the section's declarations. Build and
            repeat until the build passes; report any other error.
  compare   After the build: read `About` again and print each name whose
            implicit binders, explicit argument order, statement tokens or
            hypotheses changed.

A Record or Class outside any inner section that took the hypotheses needs
`Arguments` lines for its constructor and eliminators after its section;
`rewrite` reports it.

Usage, from the repository root (D is a directory outside the repository):

  python3 scripts/dissolve_classical.py snapshot --dir D theories/X/Y.v ...
  python3 scripts/dissolve_classical.py rewrite  --dir D theories/X/Y.v ...
  dune build ... > LOG 2>&1; python3 scripts/dissolve_classical.py from-log --dir D LOG
  python3 scripts/dissolve_classical.py compare  --dir D theories/X/Y.v ...
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SEARCH = ROOT / ".claude/skills/rocq-search"

COMMENT = ("(** The hypotheses the statements take once [R] is the cuts of\n"
           "    Reals/Dedekind; a statement that does not use them does not take them. *)\n")
OPEN = "Section Classical.\nContext `{lem : ExcludedMiddle} `{ua : Univalence}.\n"
CLOSE = "End Classical.\n"

DECL = re.compile(
    r"^(?P<lead>\s*(?:#\[[^\]]*\]\s*)?(?:(?:Global|Local|Program|Polymorphic)\s+)*"
    r"(?P<kw>Definition|Lemma|Theorem|Corollary|Proposition|Fact|Remark|Instance|Example"
    r"|Fixpoint|CoFixpoint|Record|Structure|Class|Inductive)\s+)(?P<name>[A-Za-z_][\w']*)",
    re.M)
RECORDS = {"Record", "Structure", "Class", "Inductive"}
LEM = "`{lem : ExcludedMiddle}"
UA = "`{ua : Univalence}"


def module(path: str) -> str:
    return "Quince." + path.removeprefix("theories/").removesuffix(".v").replace("/", ".")


def block(text: str) -> tuple[int, int]:
    """The span of the block, from its comment (or `Section`) to `End`."""
    start = text.index(OPEN)
    if text[:start].endswith(COMMENT):
        start -= len(COMMENT)
    end = text.index(CLOSE, start) + len(CLOSE)
    return start, end


def declarations(text: str) -> list[re.Match[str]]:
    s, e = block(text)
    return [m for m in DECL.finditer(text, s, e)]


def about(names: list[str]) -> dict[str, str]:
    """`About` of each full name, from the built library."""
    out: dict[str, str] = {}
    for i in range(0, len(names), 40):
        chunk = names[i:i + 40]
        res = subprocess.run(
            ["uv", "run", "-q", "--project", str(SEARCH), str(SEARCH / "rocq_search.py"),
             "--lines", "3000", *[f"About {n}" for n in chunk]],
            cwd=ROOT, capture_output=True, text=True)
        for blk in res.stdout.split("== About ")[1:]:
            head, _, body = blk.partition("\n")
            out[head.strip()] = body
    return out


def summary(body: str) -> dict:
    """Implicit binders, explicit arguments in order, statement tokens."""
    m = re.search(r"\nArguments \S+(.*?)\n(?=\S)", "\n" + body, re.S)
    imp: list[str] = []
    exp: list[str] = []
    if m:
        inside = False
        for t in re.sub(r"%\S+", "", m.group(1)).split():
            if t.startswith("{"):
                inside = True
            (imp if inside else exp).append(t.strip("{}()"))
            if t.endswith("}"):
                inside = False
    statement = body.split("\nArguments")[0]
    statement = re.sub(r"@\{[^}]*\}", "", statement.partition(":")[2])
    toks = Counter(t for t in re.findall(r"\w+|\S", statement)
                   if t not in {"(", ")", ",", "forall"})
    lem = "lem" in imp or "{lem :" in statement
    ua = "ua" in imp or "{ua :" in statement
    toks.pop("lem", None), toks.pop("ua", None)
    return {"implicit": sorted(x for x in imp if x not in {"lem", "ua"}),
            "explicit": exp, "tokens": dict(toks), "lem": lem, "ua": ua,
            "found": bool(body.strip()) and "not a defined object" not in body}


def snapshot_path(d: Path, f: str) -> Path:
    return d / (module(f) + ".json")


def snapshot(files: list[str], d: Path) -> int:
    d.mkdir(parents=True, exist_ok=True)
    status = 0
    for f in files:
        text = (ROOT / f).read_text()
        names = [m["name"] for m in declarations(text)]
        full = [f"{module(f)}.{n}" for n in names]
        got = about(full)
        data = {n: summary(got.get(fn, "")) for n, fn in zip(names, full)}
        missing = [n for n in names if not data[n]["found"]]
        if missing:
            print(f"{f}: no About for {' '.join(missing)} (build it first)")
            status = 1
        snapshot_path(d, f).write_text(json.dumps(data, indent=1, ensure_ascii=False))
        print(f"{f}: {len(names)} declarations, "
              f"{sum(v['lem'] or v['ua'] for v in data.values())} take lem or ua")
    return status


def rewrite(files: list[str], d: Path) -> int:
    status = 0
    for f in files:
        data = json.loads(snapshot_path(d, f).read_text())
        text = (ROOT / f).read_text()
        s, e = block(text)
        pieces: list[str] = []
        last = s
        for m in declarations(text):
            info = data.get(m["name"])
            if info is None or not (info["lem"] or info["ua"]):
                continue
            if m["kw"] in RECORDS:
                print(f"{f}: {m['kw']} {m['name']} takes lem or ua; left for a hand fix")
                status = 1
            binders = " ".join(b for b, on in ((LEM, info["lem"]), (UA, info["ua"])) if on)
            pieces += [text[last:m.end()], " " + binders]
            last = m.end()
        pieces.append(text[last:e])
        inner = "".join(pieces)
        inner = inner.removeprefix(COMMENT).removeprefix(OPEN).lstrip("\n")
        inner = inner.removesuffix(CLOSE).rstrip("\n") + "\n"
        (ROOT / f).write_text(text[:s] + inner + text[e:])
        print(f"{f}: block removed")
    return status


def compare(files: list[str], d: Path) -> int:
    status = 0
    for f in files:
        before = json.loads(snapshot_path(d, f).read_text())
        got = about([f"{module(f)}.{n}" for n in before])
        bad = 0
        for n, b in before.items():
            a = summary(got.get(f"{module(f)}.{n}", ""))
            diffs = [k for k in ("implicit", "explicit", "tokens", "lem", "ua") if a[k] != b[k]]
            if diffs:
                bad += 1
                print(f"{f}: {n}: {', '.join(diffs)} changed")
                for k in diffs:
                    print(f"    before {k}: {b[k]}\n    after  {k}: {a[k]}")
        print(f"{f}: {len(before) - bad} of {len(before)} declarations unchanged")
        status |= bool(bad)
    return status


def section_span(text: str, pos: int) -> tuple[str, int, int] | None:
    """The innermost section around pos: its name, and the spans of its
    `Section` line's end and of its `End` line's start."""
    best = None
    for m in re.finditer(r"^\s*Section (\w+)\.", text[:pos], re.M):
        e = re.compile(rf"^\s*End {m[1]}\.", re.M).search(text, m.end())
        if e and e.start() > pos and (best is None or m.end() > best[1]):
            best = (m[1], m.end(), e.start())
    return best


def bind_section(f: str, d: Path, pos: int) -> str:
    """Bind `lem` and `ua` (those the section's declarations took) at the
    start of the first `Context` of the inner section around pos, and take
    them off the declarations of that section."""
    data = json.loads(snapshot_path(d, f).read_text())
    text = (ROOT / f).read_text()
    sec = section_span(text, pos)
    if sec is None:
        return "no inner section"
    name, start, end = sec
    body = text[start:end]
    if re.search(r"^\s*Context\b[^.]*`\{(lem : ExcludedMiddle|ua : Univalence)\}", body, re.M):
        return f"section {name} already binds them"
    need_lem = need_ua = False
    for m in DECL.finditer(body):
        info = data.get(m["name"], {})
        need_lem |= info.get("lem", False)
        need_ua |= info.get("ua", False)
    if not (need_lem or need_ua):
        need_lem = need_ua = True
    body = re.sub(r" `\{lem : ExcludedMiddle\}| `\{ua : Univalence\}", "", body)
    binders = " ".join(b for b, on in ((LEM, need_lem), (UA, need_ua)) if on)
    body, n = re.subn(r"^(\s*Context)\b", lambda m: f"{m[1]} {binders}", body, count=1, flags=re.M)
    if not n:
        return f"section {name} has no Context"
    (ROOT / f).write_text(text[:start] + body + text[end:])
    return f"section {name} binds {binders}"


def from_log(log: Path, d: Path) -> int:
    """For each error a build log gives inside the `Context` of an inner
    section, bind `lem` and `ua` in that section (decision of 2026-11-19
    (night)); report every other error for a hand fix."""
    status = 0
    for m in re.finditer(r'^File "\./(\S+)", line (\d+), characters (\d+)-(\d+):',
                         log.read_text(), re.M):
        f, line, c0 = m[1], int(m[2]), int(m[3])
        text = (ROOT / f).read_text()
        lines = text.splitlines(keepends=True)
        pos = sum(len(x) for x in lines[:line - 1]) + len(lines[line - 1].encode()[:c0].decode())
        ctx = text.rfind("Context", 0, pos + len("Context"))
        if ctx == -1 or re.compile(r"\.(\s|$)").search(text, ctx).start() < pos:
            print(f"{f}:{line}: not in a Context; left for a hand fix")
            status = 1
            continue
        print(f"{f}:{line}: {bind_section(f, d, pos)}")
    return status


def main(argv: list[str]) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("step", choices=["snapshot", "rewrite", "compare", "from-log"])
    p.add_argument("--dir", required=True, type=Path, help="where snapshots are kept")
    p.add_argument("files", nargs="+", help="files under theories/; for from-log, the build log")
    a = p.parse_args(argv)
    if a.step == "from-log":
        return from_log(Path(a.files[0]), a.dir)
    return {"snapshot": snapshot, "rewrite": rewrite, "compare": compare}[a.step](a.files, a.dir)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
