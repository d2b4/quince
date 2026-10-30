#!/usr/bin/env python3
"""Tests of scripts/check_assumptions.py: the parts that read Rocq
source and Rocq output, on small strings, without a build.

Usage: test_check_assumptions.py   (exit status 1 if any case fails)
Standard library only.
"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_assumptions as c  # noqa: E402

SOURCE = """\
(** A header naming Theorem not_this. *)
Section S.
  Theorem first (x : nat) : x = x.
  (* Theorem commented_out : True. (* nested *) Theorem still_out : True. *)
  Lemma not_a_theorem : True.
  Definition s := "(* not a comment".
  Theorem second' : True.
End S.
Theorem
  third : True.
"""

OUTPUT = """\
Closed under the global context
Axioms:
Axioms.R : Type
Axioms.R0 : Axioms.R
Axioms.R1 : Axioms.R
Axioms.Rplus : forall (_ : Axioms.R) (_ : Axioms.R), Axioms.R
Axioms.Rmult : forall (_ : Axioms.R) (_ : Axioms.R), Axioms.R
Axioms.Ropp : forall _ : Axioms.R, Axioms.R
Axioms.Rinv : forall _ : Axioms.R, Axioms.R
Axioms.Rlt : forall (_ : Axioms.R) (_ : Axioms.R), Type
Axioms.R_archimedean_field : OrderedRing.IsArchimedeanField Axioms.R
Overture.isequiv_apD10 :
  forall (_ : Overture.Funext) (A : Type) (P : forall _ : A, Type)
    (f g : forall x : A, P x),
  Overture.IsEquiv Overture.apD10
Axioms:
Foo.stuck_lemma : True
Completeness.completeness : forall _ : Axioms.R, Axioms.R
"""


def cases():
    yield ("theorems outside comments, in order",
           c.THEOREM_RE.findall(c.strip_comments(SOURCE)),
           ["first", "second'", "third"])
    blocks = c.parse_output(OUTPUT)
    yield ("one block per result", len(blocks), 3)
    yield ("an allowed set passes, an Admitted lemma fails",
           c.check(["A.t", "A.u", "A.v"], blocks, {"Axioms.R", "Completeness.completeness"} | set(c.GROUPS[0][1])
                   | {"Overture.isequiv_apD10"}),
           ["assumptions: A.v rests on Foo.stuck_lemma, which audit/allowed-axioms.txt does not allow"])
    yield ("a summary counts groups, other names and closed theorems",
           c.summary(blocks),
           ["  reals: 1", "  completeness: 1", "  funext: 1", "  Foo.stuck_lemma: 1", "  none: 1"])
    yield ("the audit file requires each module once",
           c.audit_text([("A.B", ["t", "u"])]).count("From Quince Require A.B."), 1)
    mods = [(f"M{i}", ["t"]) for i in range(25)]
    yield ("the shards keep every module once, in order",
           [m for part in c.shards(mods) for m in part], mods)
    yield ("the shards are nearly equal",
           sorted({len(part) for part in c.shards(mods)}), [2, 3])


def main():
    failed = 0
    for name, got, want in cases():
        if got != want:
            print(f"FAIL {name}: got {got!r}, want {want!r}")
            failed += 1
    print(f"check_assumptions tests: {failed} failed" if failed else "check_assumptions tests: all passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
