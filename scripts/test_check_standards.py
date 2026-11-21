#!/usr/bin/env python3
"""Tests of scripts/check_standards.py, one case per rule.

Each directory under scripts/tests/standards/cases/ is a small tree laid
over scripts/tests/standards/base/: its files replace or add to the
base's, and the paths listed in its file "delete" are removed. The file
deps.d stands for dune's dependency file and is moved to where the
checker reads it. A case with a directory "committed" has that tree laid
over the base and committed first, and the rest laid over it after, so
that the check of added lines (2026-11-20) sees the rest as the batch's
lines; a case without one has no commit, and that check passes it. The checker runs on the tree, and its combined output,
followed by a line "exit N", must equal the case's file "expected". The
cases were planted when the checks moved from shell and gawk to Python
(2026-10-20), and each "expected" is what the shell script printed, so
a later change to a rule cannot silently stop it from firing.

Usage: test_check_standards.py   (exit status 1 if any case fails)
Standard library only; needs git, as the checker does.
"""

import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
FIXTURES = os.path.join(HERE, "tests", "standards")
CHECKER = os.path.join(HERE, "check_standards.py")
DEPS_FILE = os.path.join("_build", "default", "theories", ".Quince.theory.d")
CASE_FILES = {"expected", "delete"}
COMMITTED = "committed"


def lay(src, dest, skip):
    """Copy the files under src into dest, but for the top-level names in skip."""
    for d, _, names in os.walk(src):
        for n in names:
            rel = os.path.relpath(os.path.join(d, n), src)
            if rel in skip or rel.split(os.sep)[0] in skip:
                continue
            os.makedirs(os.path.join(dest, os.path.dirname(rel)), exist_ok=True)
            shutil.copyfile(os.path.join(d, n), os.path.join(dest, rel))


def build_tree(case, dest):
    """Lay the case over the base in dest, ready for the checker."""
    shutil.copytree(os.path.join(FIXTURES, "base"), dest, dirs_exist_ok=True)
    src = os.path.join(FIXTURES, "cases", case)
    if os.path.isdir(os.path.join(src, COMMITTED)):
        lay(os.path.join(src, COMMITTED), dest, set())
        subprocess.run(["git", "init", "-q"], cwd=dest, check=True)
        subprocess.run(["git", "add", "-A"], cwd=dest, check=True)
        subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@example.invalid",
                        "commit", "-q", "--no-gpg-sign", "-m", "base"], cwd=dest, check=True)
    lay(src, dest, CASE_FILES | {COMMITTED})
    delete = os.path.join(src, "delete")
    if os.path.exists(delete):
        with open(delete) as h:
            for rel in h.read().split():
                os.remove(os.path.join(dest, rel))
    if os.path.exists(os.path.join(dest, "deps.d")):
        os.makedirs(os.path.join(dest, os.path.dirname(DEPS_FILE)), exist_ok=True)
        shutil.move(os.path.join(dest, "deps.d"), os.path.join(dest, DEPS_FILE))
    # The table check lists docs/*.md with git ls-files.
    subprocess.run(["git", "init", "-q"], cwd=dest, check=True)
    subprocess.run(["git", "add", "-A"], cwd=dest, check=True)


def run(command, cwd):
    """Combined output of command, then its exit status, as "expected" holds it."""
    p = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return p.stdout.decode("utf-8", "surrogateescape") + f"exit {p.returncode}\n"


def main():
    cases = sorted(os.listdir(os.path.join(FIXTURES, "cases")))
    failed = 0
    for case in cases:
        with tempfile.TemporaryDirectory() as tmp:
            build_tree(case, tmp)
            got = run([sys.executable, CHECKER, tmp], tmp)
        with open(os.path.join(FIXTURES, "cases", case, "expected"), encoding="utf-8") as h:
            want = h.read()
        if got != want:
            failed += 1
            print(f"standards tests: {case} differs from its expected output", file=sys.stderr)
            print("--- expected\n" + want + "--- got\n" + got, file=sys.stderr)
    if failed:
        print(f"standards tests: {failed} of {len(cases)} cases failed", file=sys.stderr)
        return 1
    print(f"standards tests: {len(cases)} cases passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
