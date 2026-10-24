"""Run Rocq queries over every module the build has produced.

Usage: uv run --project .claude/skills/rocq-search \\
         .claude/skills/rocq-search/rocq_search.py 'QUERY' ['QUERY' ...]

Each QUERY is one Rocq command, such as 'About eissect' or
'Search _ inside Quince.Measure.Integral'; the final period is optional.
--lines N sets the lines shown per query (default 40).

The queries go to `rocq repl` on stdin after a `Require` of every built
module, with the load path of the repository's _CoqProject, in a scope with
its own memory cap. Rocq's compiler stops at the first module that fails to
load, which mid-batch is often one built before a module it requires was
rebuilt; the repl goes on, so such a module is skipped and named. Each query
runs under `Time`, so its output ends at Rocq's "Finished transaction" line,
and a failed query's error, on stderr, is matched to it in order.

Exit status: 0; 1 if a query failed; 2 on bad usage; 124 if the timeout
stopped the search; 137 if the memory cap did.
"""

import argparse
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]  # .claude/skills/rocq-search
TIMEOUT_SECONDS = 180
MEMORY_MAX = "3G"
WIDTH = 200
_DONE = "Finished transaction in "
_FAILED = "Finished failing transaction in "
_PROMPT = "Rocq < "
_NOISE = ("[Loading ML file", "Welcome to Rocq", "Skipping rcfile")
# A universe-polymorphic declaration prints its universe list first, as
# `name@{u u0 ... u302}`: on 2026-10-23 one such list took 18 of the 40
# lines shown and cut the statement after it. A longer list than this
# becomes its count.
SHORT_UNIVERSES = 4
_UNIVERSES = re.compile(r"@\{([\w.'\s]*?)(\|[^{}]*)?\}")


@dataclass(frozen=True)
class Answer:
    ok: bool
    lines: list[str]


def load_path(root: Path) -> tuple[list[str], list[str]]:
    """The flags of root's _CoqProject, with directories made absolute, and
    the logical name of every .vo under a directory it maps from
    _build/default/."""
    words = (root / "_CoqProject").read_text(encoding="utf-8").split()
    flags, modules, i = [], [], 0
    while i < len(words):
        if words[i] in ("-R", "-Q") and i + 2 < len(words):
            d, name = words[i + 1], words[i + 2]
            flags += [words[i], str(root / d), name]
            if d.startswith("_build/default/"):
                for vo in sorted((root / d).rglob("*.vo")):
                    modules.append(".".join([name, *vo.relative_to(root / d).with_suffix("").parts]))
            i += 3
        elif words[i] == "-arg" and i + 1 < len(words):
            flags.append(words[i + 1])
            i += 2
        else:
            i += 1
    return flags, modules


def script(preamble: str, modules: list[str], queries: list[str]) -> str:
    lines = [preamble] if preamble else []
    lines += [f"Require {m}." for m in modules]
    lines += [f"Time {q.strip().removesuffix('.')}." for q in queries]
    return "\n".join(lines) + "\n"


def short_universes(text: str) -> str:
    def count(m: re.Match) -> str:
        names = m.group(1).split()
        return m.group(0) if len(names) <= SHORT_UNIVERSES else f"@{{… {len(names)} universes}}"

    return _UNIVERSES.sub(count, text)


def answers(stdout: str) -> list[Answer]:
    """Each query that finished, in order, with what it printed, long
    universe lists shortened."""
    found, cur = [], []
    for line in stdout.replace(_PROMPT, "").splitlines():
        if line.startswith((_DONE, _FAILED)):
            found.append(Answer(line.startswith(_DONE), short_universes("\n".join(cur)).splitlines()))
            cur = []
        elif not line.startswith(_NOISE) and (line.strip() or cur):
            cur.append(line)
    return found


def stderr_blocks(stderr: str) -> list[tuple[str, list[str]]]:
    """stderr's messages, each with the command Rocq echoes under its
    "Toplevel input" header; the caret line under the echo is dropped."""
    blocks: list[tuple[str, list[str]]] = []
    for line in stderr.replace(_PROMPT, "").splitlines():
        if line.startswith("Toplevel input"):
            blocks.append(("", []))
        elif not blocks:
            continue
        elif line.startswith(">"):
            if not blocks[-1][0]:
                blocks[-1] = (line[1:].strip(), blocks[-1][1])
        elif line.strip():
            blocks[-1][1].append(line.strip())
    return blocks


def errors(stderr: str) -> list[str]:
    """Each failed query's error, in order; a warning has no "Error:"."""
    return [" ".join(msg) for cmd, msg in stderr_blocks(stderr)
            if cmd.startswith("Time ") and any(m.startswith("Error") for m in msg)]  # fmt: skip


def skipped(stderr: str) -> list[str]:
    """The modules whose Require failed."""
    return [cmd.split()[1].removesuffix(".") for cmd, msg in stderr_blocks(stderr)
            if cmd.startswith("Require ") and any(m.startswith("Error") for m in msg)]  # fmt: skip


def report(queries: list[str], found: list[Answer], errs: list[str], skip: list[str],
           status: int, lines: int) -> tuple[str, int]:  # fmt: skip
    out, failed, errs_left = [], False, iter(errs)
    for k, q in enumerate(queries):
        out.append(f"== {q}")
        if k >= len(found):
            out.append("(not run)")
            continue
        a = found[k]
        if not a.ok:
            failed = True
            out.append(next(errs_left, "Error (no message)"))
            continue
        out += [ln[:WIDTH] for ln in a.lines[:lines]] or ["(nothing)"]
        if len(a.lines) > lines:
            out.append(f"… {len(a.lines) - lines} more lines; narrow the query")
    if skip:
        out.append(f"-- {len(skip)} modules skipped (built before a module they need, "
                   "or missing); build one to search it:")  # fmt: skip
        out += [f"   {m}" for m in skip[:10]] + (["   …"] if len(skip) > 10 else [])
    stop = {124: "the timeout stopped the search", 137: "the memory cap stopped the search"}
    if status:
        out.append("-- " + stop.get(status, f"rocq repl exited with status {status}"))
        return "\n".join(out), status
    return "\n".join(out), 1 if failed else 0


def command(flags: list[str]) -> list[str]:
    cmd = ["timeout", str(TIMEOUT_SECONDS), "opam", "exec", f"--switch={ROOT}", "--",
           "rocq", "repl", "-q", *flags]  # fmt: skip
    if shutil.which("systemd-run"):
        cmd = ["systemd-run", "--user", "--scope", "--quiet", "-p", f"MemoryMax={MEMORY_MAX}",
               "-p", "MemorySwapMax=0", *cmd]  # fmt: skip
    return cmd


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description="Rocq queries over every built module.")
    parser.add_argument("queries", nargs="+", metavar="QUERY")
    parser.add_argument("--lines", type=int, default=40)
    args = parser.parse_args(argv)
    config = tomllib.loads((HERE / "pyproject.toml").read_text(encoding="utf-8"))
    preamble = config.get("tool", {}).get("rocq-search", {}).get("preamble", "")
    flags, modules = load_path(ROOT)
    with tempfile.TemporaryDirectory() as tmp:
        p = subprocess.run(command(flags), input=script(preamble, modules, args.queries), cwd=tmp,
                           capture_output=True, text=True, check=False)  # fmt: skip
    text, status = report(args.queries, answers(p.stdout), errors(p.stderr), skipped(p.stderr),
                          p.returncode, args.lines)  # fmt: skip
    print(text)
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
