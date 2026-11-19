#!/usr/bin/env python3
"""Tests of scripts/lem_conclusions.py: the parts that read Rocq output,
on small strings, without a build.

Usage: test_lem_conclusions.py   (exit status 1 if any case fails)
Standard library only.
"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lem_conclusions as c  # noqa: E402

R = "Dedekind.R"
LE = f"@Operations.le {R} Dedekind.R_le"
LT = f"@Operations.lt {R} Dedekind.R_lt"
ZERO = f"(@Operations.zero {R} Dedekind.R_zero)"
BINDERS = "forall (lem : ExcludedMiddle.ExcludedMiddle) (ua : Universe.Univalence) (x : Dedekind.R),"

OUTPUT = """\
@A.t
     : forall (_ : ExcludedMiddle.ExcludedMiddle), @Overture.paths Dedekind.R x x
@A.u
     : forall (f : forall _ : nat, Dedekind.R), @Overture.paths Dedekind.R (match n with
| @Overture.O => f 0
| @Overture.S m => f m
end) x
@A.v
     : Overture.Empty
"""


def cases():
    yield ("top-level words keep parenthesised groups",
           c.split_top("@f (g x) (h (y z)) w"), ["@f", "(g x)", "(h (y z))", "w"])
    yield ("outer parentheses go, inner ones stay",
           [c.unparen("((a b))"), c.unparen("(a) (b)")], ["a b", "(a) (b)"])
    yield ("the conclusion is below every forall",
           c.conclusion(f"{BINDERS} forall (_ : {LE} {ZERO} x), ({LT} {ZERO} x)"),
           f"{LT} {ZERO} x")
    yield ("paths in the reals, and between functions into them",
           [c.kind(f"{BINDERS} @Overture.paths {R} x x"),
            c.kind(f"@Overture.paths (forall _ : nat, {R}) f g"),
            c.kind("@Overture.paths nat n n")],
           ["eq R", "eq fun R", "eq other"])
    yield ("order of the reals, and of another type",
           [c.kind(f"{BINDERS} {LE} {ZERO} x"), c.kind(f"{LT} {ZERO} x"),
            c.kind("@Operations.le ExtendedReal.ennreal ExtendedReal.ennreal_le a b")],
           ["le R", "lt R", "le other"])
    yield ("a negation ends in Empty",
           c.kind(f"{BINDERS} forall (_ : {LT} x x), Overture.Empty"), "neg")
    yield ("a disjunction and an existence are positive",
           [c.kind(f"sum ({LT} x y) ({LT} y x)"), c.kind("@sig nat P"),
            c.kind("@Trunc.trunctype_type (Overture.trunc_S Overture.minus_two) (Core.merely T)"),
            c.kind("@Trunc.trunctype_type (Overture.trunc_S Overture.minus_two) (V x)")],
           ["sum", "exists", "exists", "other member"])
    yield ("a product is stable when both sides are, else it takes the unstable side",
           [c.kind(f"prod ({LE} x y) (@Overture.paths {R} x y)"),
            c.kind(f"Iff.iff ({LE} x y) ({LT} x y)")],
           ["le R", "lt R"])
    yield ("another head is named",
           c.kind(f"{BINDERS} @Sequences.Un_cv lem ua u x"), "other Sequences.Un_cv")
    yield ("one type per Check, a match joined onto one line",
           [t[:20] for t in c.parse_types(OUTPUT)],
           ["forall (_ : Excluded", "forall (f : forall _", "Overture.Empty"])
    yield ("the match's lines are kept",
           c.parse_types(OUTPUT)[1].endswith("| @Overture.S m => f m end) x"), True)
    yield ("a statement uses its binder only where a definition takes it",
           [c.in_statement(f"{BINDERS} @Abs.Rabs lem ua x"),
            c.in_statement(f"{BINDERS} {LE} {ZERO} x"),
            c.in_statement(f"forall (_ : ExcludedMiddle.ExcludedMiddle), {LE} {ZERO} x"),
            c.in_statement(f"forall (lem : ExcludedMiddle.ExcludedMiddle), {LE} lemma x")],
           [True, False, False, False])
    yield ("the definitions applied to the binder",
           sorted(c.lem_heads(f"{BINDERS} @Overture.paths {R} (@Abs.Rabs lem ua x) "
                              f"(@Dedekind.R_inv lem ua (@Exp.exp lem ua x))")),
           ["Abs.Rabs", "Dedekind.R_inv", "Exp.exp"])
    yield ("a summary splits each kind by where excluded middle is used",
           c.summary(["eq R", "eq R", "lt R", "other A.b"], [True, False, True, True]),
           ["lem_conclusions: 4 theorems use excluded middle; 2 conclude a stable kind "
            "(eq R, eq fun R, le R, neg), 1 of them with a statement that does not use it",
            "  kind: theorems (statement uses it / proof only)",
            "  eq R: 2 (1 / 1)", "  lt R: 1 (1 / 0)", "  other A.b: 1 (1 / 0)"])

    one = f"(@Operations.one {R} Dedekind.R_one)"
    two = f"(@Operations.plus {R} Dedekind.R_plus {one} {one})"
    inv = f"@Operations.inv {R} (@Dedekind.R_inv lem ua)"
    yield ("the first term is a group or a word",
           [c.first_term(" (a (b)) c)"), c.first_term("L) x")], ["(a (b))", "L"])
    yield ("the divisors follow each R_inv division",
           c.divisors(f"{BINDERS} @Overture.paths {R} (@Operations.mult {R} Dedekind.R_mult x "
                      f"({inv} {two})) ({inv} L)"),
           [two, "L"])
    yield ("evidently positive divisors: numerals, successors, and what they build",
           [c.evident_sign(two), c.evident_sign("(Dedekind.INR (Overture.S n))"),
            c.evident_sign("(Dedekind.INR n)"),
            c.evident_sign(f"(@Operations.plus {R} Dedekind.R_plus {one} (Dedekind.INR n))"),
            c.evident_sign(f"(@Operations.mult {R} Dedekind.R_mult {two} (Dedekind.INR n))"),
            c.evident_sign(f"(Pow.pow {two} n)"), c.evident_sign("L")],
           ["pos", "pos", "nonneg", "pos", "nonneg", "pos", None])
    yield ("a summary of the divisions names the theorems R_inv alone holds",
           c.divisor_summary(["A.a", "A.b", "A.c"],
                             [f"{BINDERS} @Overture.paths {R} ({inv} {two}) x",
                              f"{BINDERS} @Overture.paths {R} ({inv} {two}) (@Abs.Rabs lem ua x)",
                              f"{BINDERS} @Overture.paths {R} ({inv} x) x"]),
           ["lem_conclusions: 3 statements apply Dedekind.R_inv; 3 divisions, "
            "2 by an evidently positive divisor",
            "  theorems dividing only by such divisors: 2, 1 of them naming no other "
            "classical definition:",
            "    A.a"])


def main():
    failed = 0
    for name, got, want in cases():
        if got != want:
            print(f"FAIL {name}: got {got!r}, want {want!r}")
            failed += 1
    print(f"lem_conclusions tests: {failed} failed" if failed else "lem_conclusions tests: all passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
