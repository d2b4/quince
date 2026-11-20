#!/usr/bin/env python3
"""Tests of scripts/importers.py: reading dune's dependency file and
closing the imports, on small strings, without a build.

Usage: test_importers.py   (exit status 1 if any case fails)
Standard library only.
"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importers as i  # noqa: E402

HOTT = "/sw/_opam/lib/coq/user-contrib/HoTT/Basics.vo"

# A imports nothing of theories/; B imports A; C imports B; D imports A
# and C; E stands alone. The second line of B is the one an older dune
# writes for .vos files; reading it would add an entry "Reals/B.".
DEPS = f"""\
Reals/A.vo Reals/A.glob Reals/A.v.beautified Reals/A.required_vo: Reals/A.v {HOTT}
Reals/B.vo Reals/B.glob Reals/B.v.beautified Reals/B.required_vo: Reals/B.v {HOTT} Reals/A.vo
Reals/B.vos Reals/B.vok Reals/B.required_vos: Reals/B.v Reals/A.vos Reals/E.vos
Analysis/C.vo Analysis/C.glob Analysis/C.v.beautified Analysis/C.required_vo: Analysis/C.v Reals/B.vo
Analysis/D.vo Analysis/D.glob Analysis/D.v.beautified Analysis/D.required_vo: Analysis/D.v Reals/A.vo Analysis/C.vo
Reals/E.vo Reals/E.glob Reals/E.v.beautified Reals/E.required_vo: Reals/E.v {HOTT}
"""


def cases():
    direct = i.parse_deps(DEPS)
    yield ("every file with a .vo line has an entry",
           sorted(direct), ["Analysis/C", "Analysis/D", "Reals/A", "Reals/B", "Reals/E"])
    yield ("a dependency outside theories/ is not read",
           direct["Reals/B"], {"Reals/A"})
    yield ("importers through other files are counted",
           i.importers(direct, "Reals/A"), {"Reals/B", "Analysis/C", "Analysis/D"})
    yield ("a file is not its own importer",
           i.importers(direct, "Analysis/C"), {"Analysis/D"})
    yield ("a file nothing imports has none",
           i.importers(direct, "Reals/E"), set())
    yield ("a path is read with or without theories/ and .v",
           [i.module_of(p) for p in ["theories/Reals/A.v", "Reals/A.v", "Reals/A"]],
           ["Reals/A"] * 3)


def main():
    failed = 0
    for name, got, want in cases():
        if got != want:
            print(f"FAIL {name}: got {got!r}, want {want!r}")
            failed += 1
    print(f"importers tests: {failed} failed" if failed else "importers tests: all passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
