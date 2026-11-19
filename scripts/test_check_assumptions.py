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
Universe.Univalence : Type
ExcludedMiddle.LEM :
  forall (_ : ExcludedMiddle.ExcludedMiddle) (P : Type) (_ : Overture.IsHProp P),
  sum P (forall _ : P, Overture.Empty)
Overture.isequiv_apD10 :
  forall (_ : Overture.Funext) (A : Type) (P : forall _ : A, Type)
    (f g : forall x : A, P x),
  Overture.IsEquiv Overture.apD10
Axioms:
Foo.stuck_lemma : True
ExcludedMiddle.ExcludedMiddle : Type
"""

# Four results: excluded middle bound and used; bound and unused; bound
# and unused again; not bound.
LEM_OUTPUT = """\
Axioms:
ExcludedMiddle.LEM : forall (_ : ExcludedMiddle.ExcludedMiddle) (P : Type), P
ExcludedMiddle.ExcludedMiddle : Type
Axioms:
ExcludedMiddle.ExcludedMiddle : Type
Universe.Univalence : Type
Axioms:
ExcludedMiddle.ExcludedMiddle : Type
Closed under the global context
"""

LEM_EXCEPTIONS = """\
# a comment
Quince.A.unused_listed its statement names a classical definition

Quince.A.used it uses excluded middle after all
Quince.A.no_reason
"""


def cases():
    yield ("theorems outside comments, in order",
           c.THEOREM_RE.findall(c.strip_comments(SOURCE)),
           ["first", "second'", "third"])
    blocks = c.parse_output(OUTPUT)
    yield ("one block per result", len(blocks), 3)
    yield ("an allowed set passes, an Admitted lemma fails",
           c.check(["A.t", "A.u", "A.v"], blocks, {"Universe.Univalence", "ExcludedMiddle.LEM",
                                              "ExcludedMiddle.ExcludedMiddle", "Overture.isequiv_apD10"}),
           ["assumptions: A.v rests on Foo.stuck_lemma, which audit/allowed-axioms.txt does not allow"])
    yield ("a summary counts groups, other names and closed theorems",
           c.summary(blocks),
           ["  funext: 1", "  univalence: 1", "  lem: 2", "  Foo.stuck_lemma: 1", "  none: 1"])
    yield ("the audit file requires each module once",
           c.audit_text([("A.B", ["t", "u"])]).count("From Quince Require A.B."), 1)
    lem_blocks = c.parse_output(LEM_OUTPUT)
    lem_theorems = ["Quince.A.used", "Quince.A.unused", "Quince.A.unused_listed", "Quince.A.none"]
    yield ("excluded middle bound without its axiom is unused",
           c.lem_unused(lem_theorems, lem_blocks), ["Quince.A.unused", "Quince.A.unused_listed"])
    exceptions, failures = c.parse_lem_exceptions(LEM_EXCEPTIONS)
    yield ("an exception keeps its reason",
           exceptions["Quince.A.unused_listed"], "its statement names a classical definition")
    yield ("an exception without a reason fails",
           failures, ["assumptions: audit/lem-exceptions.txt lists Quince.A.no_reason without a reason"])
    yield ("an unlisted unused binder fails, and so does an entry naming no such theorem",
           c.check_lem(lem_theorems, lem_blocks, exceptions),
           ["assumptions: Quince.A.unused takes ExcludedMiddle but its proof never uses it "
            "(no ExcludedMiddle.LEM); drop the binder, or list it in audit/lem-exceptions.txt "
            "with the reason it needs it",
            "assumptions: audit/lem-exceptions.txt lists Quince.A.no_reason, which is no theorem "
            "taking ExcludedMiddle without using it; remove the entry",
            "assumptions: audit/lem-exceptions.txt lists Quince.A.used, which is no theorem "
            "taking ExcludedMiddle without using it; remove the entry"])
    yield ("every unused binder listed passes",
           c.check_lem(lem_theorems, lem_blocks,
                       {"Quince.A.unused": "r", "Quince.A.unused_listed": "r"}), [])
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
