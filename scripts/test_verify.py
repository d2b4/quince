#!/usr/bin/env python3
"""Tests of scripts/verify.py: the choice of failing lines, on a small
log, and whole runs on stand-in commands (a clean run, a failing run, a
run past its timeout), without a build.

Usage: test_verify.py   (exit status 1 if any case fails)
Standard library only.
"""

import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify as v  # noqa: E402

LOG = """\
OPAM_SWITCH='.' ./scripts/verify_toolchain.sh
Toolchain verified: The Rocq Prover, version 9.1.1.
opam exec --switch=. -- dune build -j8
File "./theories/A/B.v", line 241, characters 39-52:
Error:
In environment
x : nat
The term "x" has type "nat" while it is expected to have type "bool".

noise after the report
standards: theories/A/C.v: header has no License line
standards: 1 failure
make: *** [Makefile:32: verify] Error 1
"""


def run(args):
    """verify.py's stdout lines and exit status for [args]."""
    with tempfile.TemporaryDirectory() as d:
        p = subprocess.run([sys.executable, "-I", os.path.join(HERE, "verify.py"),
                            "--log", os.path.join(d, "log")] + args,
                           capture_output=True, text=True)
    return p.stdout.splitlines(), p.returncode


def cases():
    yield ("a Rocq report runs to the blank line; other failures one line each",
           v.failing_lines(LOG.splitlines()),
           ['File "./theories/A/B.v", line 241, characters 39-52:', "Error:", "In environment",
            "x : nat", 'The term "x" has type "nat" while it is expected to have type "bool".',
            "standards: theories/A/C.v: header has no License line", "standards: 1 failure",
            "make: *** [Makefile:32: verify] Error 1"])
    yield ("the audit's count is not a failure",
           v.failing_lines(["assumptions: 12 theorems rest only on axioms audit/allowed-axioms.txt allows"]),
           [])
    out, status = run(["--", "sh", "-c", "echo building; echo 'assumptions: 3 theorems rest only on x'"])
    yield ("a clean run prints the summary alone, with the last line", (len(out), status), (1, 0))
    yield ("the summary names the exit status", out[0].startswith("verify: exit 0 in "), True)
    yield ("and ends with the last line of output", out[0].endswith("last line: assumptions: 3 theorems rest only on x"), True)
    out, status = run(["--", "sh", "-c", "echo fine; echo 'Error: broken'; echo more; exit 2"])
    yield ("a failing run prints the report, then the summary",
           (out[:2], out[-1].startswith("verify: exit 2 in "), status),
           (["Error: broken", "more"], True, 2))
    out, status = run(["--timeout", "1", "--", "sh", "-c", "sleep 30"])
    yield ("a run past its timeout is stopped and exits 124",
           (status, out[-1].startswith("verify: timed out after 1s in ")), (124, True))


def main():
    failed = 0
    for name, got, want in cases():
        if got != want:
            print(f"FAIL {name}: got {got!r}, want {want!r}")
            failed += 1
    print(f"verify tests: {failed} failed" if failed else "verify tests: all passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
