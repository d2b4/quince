#!/usr/bin/env python3
"""Tests of scripts/prune_imports.py: reading import commands, writing
them one module per line, reading `.glob` references, re-export
closures, candidates and the dependency order, on small strings,
without a build or `rocq`.

Usage: test_prune_imports.py   (exit status 1 if any case fails)
Standard library only.
"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prune_imports as p  # noqa: E402

FILE = """\
(** A header. *)
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms
  Order Abs.
From Quince.Reals Require Import Clamp. (* kept: a comment *)
From Quince.Reals Require Export Derived.
Definition x := 0.""".split("\n")

failures = []


def check(name, got, want):
    if got != want:
        failures.append(f"{name}: got {got!r}, want {want!r}")


cmds = p.parse_commands(FILE)
check("commands", [(c["start"], c["end"], c["dir"], c["kind"], c["modules"], c["comment"])
                   for c in cmds],
      [(2, 2, "Hierarchy", "Import", ["Operations", "Notations"], False),
       (3, 4, "Reals", "Import", ["Axioms", "Order", "Abs"], False),
       (5, 5, "Reals", "Import", ["Clamp"], True),
       (6, 6, "Reals", "Export", ["Derived"], False)])

check("remove one of a multi-line command",
      p.remove_modules(FILE, {(3, "Order")})[3:6],
      ["From Quince.Reals Require Import Axioms.",
       "From Quince.Reals Require Import Abs.",
       "From Quince.Reals Require Import Clamp. (* kept: a comment *)"])
check("remove a whole command",
      p.remove_modules(FILE, {(2, "Operations"), (2, "Notations")})[2],
      "From Quince.Reals Require Import Axioms")
check("other lines untouched", p.remove_modules(FILE, set()), FILE)

GLOB = """\
DIGEST 0123
FQuince.Test.File
R10:15 HoTT.Basics <> <> lib
R12:20 Quince.Hierarchy.Operations <> <> lib
R20:25 Quince.Reals.Axioms <> R ax
R30:31 Quince.Hierarchy.Notations <> ::x_scope:x_'+'_x not
binder Quince.Test.File <> x:1 var
"""
refs = p.glob_libraries(GLOB)
check("glob, import commands left out", refs, {"Quince.Reals.Axioms", "Quince.Hierarchy.Notations"})

SOURCES = {
    "Reals/Abs": ["From Quince.Reals Require Export Axioms."],
    "Reals/Order": ["From Quince.Reals Require Import Axioms."],
    "Reals/Axioms": [],
}
read = SOURCES.get
check("closure through Export", p.reexport_closure("Reals/Abs", read),
      {"Reals/Abs", "Reals/Axioms"})
check("closure not through Import", p.reexport_closure("Reals/Order", read), {"Reals/Order"})

# Operations and Order are never referenced; Abs re-exports Axioms, which
# is; Clamp's command holds a comment; Derived is an Export.
check("candidates", p.candidates(FILE, refs, read, "Test/File"),
      [(2, "Operations"), (3, "Order")])

deps = {"D/A": set(), "D/B": {"D/A", "X/Y"}, "D/C": {"D/B"}, "D/E": set()}
check("dependency order", p.dependency_order(["D/C", "D/B", "D/A", "D/E"], deps),
      ["D/A", "D/E", "D/B", "D/C"])

if failures:
    print("\n".join(failures))
    sys.exit(1)
print("prune_imports tests: all passed")
