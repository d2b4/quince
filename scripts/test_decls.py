#!/usr/bin/env python3
"""Tests of scripts/decls.py on a small theories/ tree written to a
temporary directory: statements without proofs or bodies, comments
removed, qualified names kept whole, attributes and anonymous
instances, module and name patterns, and the exit status.

Usage: test_decls.py   (exit status 1 if any case fails)
Standard library only.
"""

import contextlib
import io
import os
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import decls as d  # noqa: E402

SOURCE = """\
(** A header naming Lemma not_this : False. *)
Section S.
  Context (n : nat).
  Lemma first (x : nat)
    (* a comment (* nested *) inside *) : Nat.add x 0 = x.
  Proof. reflexivity. Qed.
  Definition twice (k : nat) : nat := k + k.
  #[local] Instance : IsHSet nat := _.
  Global Instance hset_bool `{Funext} : IsHSet Bool.
  Proof. exact _. Qed.
End S.
Inductive two := a | b.
Theorem
  third {f : nat -> nat} (h : forall x, f x = x) : f 0 = 0.
"""


def run(argv):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        status = d.main(argv)
    return out.getvalue().splitlines(), status


def cases(root):
    path = os.path.join(root, "theories", "A", "B.v")
    yield ("declarations in order, without proofs, bodies or comments",
           d.declarations(path),
           [(4, "Lemma", "first", "first (x : nat) : Nat.add x 0 = x"),
            (7, "Definition", "twice", "twice (k : nat) : nat"),
            (8, "Instance", "(anonymous)", ": IsHSet nat"),
            (9, "Instance", "hset_bool", "hset_bool `{Funext} : IsHSet Bool"),
            (12, "Inductive", "two", "two"),
            (13, "Theorem", "third", "third {f : nat -> nat} (h : forall x, f x = x) : f 0 = 0")])
    for form in ("A/B", "A.B", "Quince.A.B", "theories/A/B.v"):
        out, status = run([form, "--root", root])
        yield (f"the module form {form} lists the whole file", (len(out), status), (6, 0))
    out, status = run(["^t", "--root", root])
    yield ("a name pattern matches across files, with file:line and kind",
           (out, status),
           (["theories/A/B.v:7  Definition  twice (k : nat) : nat",
             "theories/A/B.v:12  Inductive  two",
             "theories/A/B.v:13  Theorem  third {f : nat -> nat} (h : forall x, f x = x) : f 0 = 0",
             "theories/C.v:1  Lemma  tail_lemma : True"], 0))
    out, status = run(["^t", "--max", "1", "--root", root])
    yield ("--max counts the rest", (out[-1], status), ("... 3 more matches (--max)", 0))
    yield ("no match exits 1", run(["^nothing$", "--root", root]), ([], 1))


def main():
    failed = 0
    with tempfile.TemporaryDirectory() as root:
        os.makedirs(os.path.join(root, "theories", "A"))
        with open(os.path.join(root, "theories", "A", "B.v"), "w") as h:
            h.write(SOURCE)
        with open(os.path.join(root, "theories", "C.v"), "w") as h:
            h.write("Lemma tail_lemma : True.\nProof. exact tt. Qed.\n")
        for name, got, want in cases(root):
            if got != want:
                print(f"FAIL {name}: got {got!r}, want {want!r}")
                failed += 1
    print(f"decls tests: {failed} failed" if failed else "decls tests: all passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
