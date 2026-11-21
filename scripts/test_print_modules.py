#!/usr/bin/env python3
"""Tests of scripts/print_modules.py: reading `Print Module` and `About`
output, and comparing two printings, on small strings and a scratch
directory, without a build or `rocq`.

Usage: test_print_modules.py   (exit status 1 if any case fails)
Standard library only.
"""

import io
import os
import sys
import tempfile
from contextlib import redirect_stdout

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import print_modules as p  # noqa: E402

# A `Print Module` output as Rocq 9.1.1 prints it under `Set Printing
# All`: the header names the module, an opaque constant is a
# `Parameter`, a nested module is one line, a record is printed whole.
PRINTED = """\
Module
Definition
:= Struct
     Record IsSemiGroup@{u} (A : Type) : Type := Build_IsSemiGroup
       { sg_set : Overture.IsTrunc_internal A minus_two }.
     Definition sg_set : forall (A : Type) (_ : @IsSemiGroup A), Type.
     Parameter lemma_one :
       forall x : Rationals.Q, @Overture.paths Bool.Bool x x.
     Definition inst_Q' : Operations.Apart Rationals.Q.
     Module Inner
     Module Type Sig
     Definition α_map : Type.
   End
"""

ONE_LINE = "Module N := Struct Definition t2 : nat. Module M End"

ABOUT = """\
Q.t1@{} : nat

Q.t1 is universe polymorphic
Q.t1 is transparent
Expands to: Constant T.Q.t1
Declared in library T.Q, line 2, characters 11-13
"""


def cases():
    consts, subs = p.items(PRINTED)
    yield ("transparent and opaque constants are read, in order",
           consts, ["sg_set", "lemma_one", "inst_Q'", "α_map"])
    yield ("a nested module is read, a module type is not",
           subs, ["Inner"])
    yield ("the header's module name is not an item",
           "Definition" in consts, False)
    yield ("a one-line printing is read",
           p.items(ONE_LINE), (["t2"], ["M"]))
    yield ("transparency is read from About",
           p.about_state(ABOUT), "transparent")
    yield ("an opaque About",
           p.about_state(ABOUT.replace("is transparent", "is opaque")), "opaque")
    yield ("an About without the line gives None",
           p.about_state("foo : nat\n"), None)
    yield ("the source position is dropped from About",
           p.clean_about(ABOUT),
           ABOUT.replace("Declared in library T.Q, line 2, characters 11-13\n", ""))
    yield ("the logical name of a module",
           p.logical("Reals/Order"), "Quince.Reals.Order")
    yield ("a part that could not be printed is unchecked",
           [p.unchecked(t) for t in
            [b"## Print Module M\nx\n## UNPRINTED M.c\n", b"## FAILED M\nerr",
             b"## Print Module M\nx\n"]],
           [True, True, False])
    yield ("batches cover the list in order",
           p.batches(list("abcde"), 2), [["a", "b"], ["c", "d"], ["e"]])
    yield from tree_cases()


def write(root, rel, text):
    path = os.path.join(root, rel)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)


def tree_cases():
    with tempfile.TemporaryDirectory() as d:
        tree = os.path.join(d, "tree")
        write(tree, "Reals/Order.vo", "")
        write(tree, "Hierarchy/Monoid.vo", "")
        write(tree, "Hierarchy/Monoid.glob", "")
        yield ("modules are the .vo files, sorted",
               p.modules_of(tree), ["Hierarchy/Monoid", "Reals/Order"])
        base, new = os.path.join(d, "base"), os.path.join(d, "new")
        write(base, "A/Same.txt", "x")
        write(new, "A/Same.txt", "x")
        out = io.StringIO()
        with redirect_stdout(out):
            same = p.main(["compare", base, new])
        yield ("identical printings compare equal", same, 0)
        write(base, "A/Diff.txt", "x")
        write(new, "A/Diff.txt", "y")
        write(base, "B/Gone.txt", "x")
        out = io.StringIO()
        with redirect_stdout(out):
            diff = p.main(["compare", base, new])
        yield ("a difference fails the comparison", diff, 1)
        weak = os.path.join(d, "weak")
        write(weak, "D/Weak.txt", "## Print without Printing All D.big\nx\n")
        out = io.StringIO()
        with redirect_stdout(out):
            weak_status = p.main(["compare", weak, weak])
        yield ("a body printed without Printing All does not fail", weak_status, 0)
        write(base, "C/Big.txt", "## Print Module C\n## UNPRINTED C.big\n")
        write(new, "C/Big.txt", "## Print Module C\n## UNPRINTED C.big\n")
        write(base, "D/Weak.txt", "## Print without Printing All D.big\nx\n")
        write(new, "D/Weak.txt", "## Print without Printing All D.big\nx\n")
        out = io.StringIO()
        with redirect_stdout(out):
            p.main(["compare", base, new])
        yield ("each difference is named",
               sorted(line for line in out.getvalue().splitlines()
                      if not line.startswith("compared")),
               ["body compared without Printing All: D.big", "differs: A/Diff",
                "only in base: B/Gone", "unchecked: C/Big"])


def main():
    failed = 0
    for name, got, want in cases():
        if got != want:
            print(f"FAIL {name}: got {got!r}, want {want!r}")
            failed += 1
    print(f"print_modules tests: {failed} failed" if failed
          else "print_modules tests: all passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
