"""Tests of rocq_search.py on Rocq output trimmed from `rocq repl` runs of
2026-10-23, and on a small tree with a _CoqProject.

Usage: uv run --project .claude/skills/rocq-search python -m unittest \\
         discover -s .claude/skills/rocq-search
"""

import tempfile
import unittest
from pathlib import Path

import rocq_search as rs

STDOUT = """Welcome to Rocq 9.1.1
Skipping rcfile loading.
[Loading ML file rocq-runtime.plugins.ltac ... done]
eissect : f^-1 o f == idmap

Declared in library HoTT.Basics.Overture, line 516, characters 2-9
Finished transaction in 0. secs (0.u,0.s) (successful)
Finished failing transaction in 0. secs (0.u,0.s) (failure)
Finished transaction in 0.1 secs (0.u,0.s) (successful)
"""
STDERR = """
Rocq < Rocq < Toplevel input, characters 0-30:
> Require Quince.Measure.Fubini.
> ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
Error:
Cannot find library Quince.Measure.ProductUnique in loadpath

Rocq < Rocq < Toplevel input, characters 5-20:
> Time Search "x".
>      ^^^^^^^^^^
Warning: a warning, not an error.

Rocq < Toplevel input, characters 11-22:
> Time Check nonexistent.
>            ^^^^^^^^^^^
Error: The reference nonexistent was not found in the current environment.
"""
QUERIES = ["About eissect", "Check nonexistent", 'Search "x"']


class ParseTest(unittest.TestCase):
    def test_answers_split_at_each_finished_line_without_the_banner(self):
        found = rs.answers(STDOUT)
        self.assertEqual([a.ok for a in found], [True, False, True])
        self.assertEqual(found[0].lines[0], "eissect : f^-1 o f == idmap")
        self.assertEqual(found[2].lines, [])

    def test_errors_are_the_failed_queries_without_warnings_or_requires(self):
        self.assertEqual(
            rs.errors(STDERR), ["Error: The reference nonexistent was not found in the current environment."]
        )

    def test_a_failed_require_is_a_skipped_module(self):
        self.assertEqual(rs.skipped(STDERR), ["Quince.Measure.Fubini"])


class UniversesTest(unittest.TestCase):
    def test_a_long_universe_list_becomes_its_count(self):
        out = "freeze@{u u0 u1 u2\nu3 u4 u5} :\nforall x, x = x\nFinished transaction in 0. secs\n"
        self.assertEqual(rs.answers(out)[0].lines, ["freeze@{… 7 universes} :", "forall x, x = x"])

    def test_a_short_list_and_one_with_constraints(self):
        self.assertEqual(rs.short_universes("seq_update@{u} :"), "seq_update@{u} :")
        self.assertEqual(rs.short_universes("f@{u u0 u1 u2 u3 | u < u0} :"), "f@{… 5 universes} :")


class ReportTest(unittest.TestCase):
    def test_each_query_gets_its_answer_or_its_error(self):
        text, status = rs.report(QUERIES, rs.answers(STDOUT), rs.errors(STDERR), rs.skipped(STDERR), 0, 40)
        self.assertEqual(status, 1)
        self.assertIn("== Check nonexistent\nError: The reference nonexistent", text)
        self.assertIn('== Search "x"\n(nothing)', text)
        self.assertIn("-- 1 modules skipped", text)
        self.assertIn("   Quince.Measure.Fubini", text)

    def test_a_long_answer_is_cut_per_query(self):
        found = [rs.Answer(True, [f"l{i}" for i in range(5)]), rs.Answer(True, ["x" * 300])]
        text, status = rs.report(["A", "B"], found, [], [], 0, 3)
        self.assertEqual(status, 0)
        self.assertIn("l2\n… 2 more lines; narrow the query\n== B", text)
        self.assertIn("\n" + "x" * 200 + "\n", text + "\n")
        self.assertNotIn("x" * 201, text)

    def test_a_stopped_search_marks_the_queries_it_did_not_reach(self):
        text, status = rs.report(["A", "B"], [rs.Answer(True, ["a"])], [], [], 137, 40)
        self.assertEqual(status, 137)
        self.assertIn("== B\n(not run)", text)
        self.assertTrue(text.endswith("-- the memory cap stopped the search"))


class ScriptTest(unittest.TestCase):
    def test_the_load_path_and_the_built_modules(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "_CoqProject").write_text("-R _build/default/theories Q\n-Q audit Q.Audit\n-arg -noinit\n")
            for f in ("_build/default/theories/A/One.vo", "_build/default/theories/B.vo", "audit/C.vo"):
                (root / f).parent.mkdir(parents=True, exist_ok=True)
                (root / f).touch()
            flags, modules = rs.load_path(root)
        self.assertEqual(flags, ["-R", f"{root}/_build/default/theories", "Q", "-Q", f"{root}/audit", "Q.Audit",
                                 "-noinit"])  # fmt: skip
        self.assertEqual(modules, ["Q.A.One", "Q.B"])

    def test_the_script_requires_each_module_then_times_each_query(self):
        self.assertEqual(
            rs.script("From HoTT Require Import Basics.", ["Q.B"], ["About ap.", " Search nat "]),
            "From HoTT Require Import Basics.\nRequire Q.B.\nTime About ap.\nTime Search nat.\n",
        )


if __name__ == "__main__":
    unittest.main()
