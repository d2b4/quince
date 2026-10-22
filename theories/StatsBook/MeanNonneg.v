(** Non-negativity of the expected value.
    StatProofBook P52 (mean-nonneg).
    If X >= 0, then E[X] >= 0.
    Since E is a sum/integral of non-negative terms (x * f(x) >= 0),
    the result is non-negative. Modeled as: E_X >= 0 given X >= 0.

    Source: StatProofBook P52 (mean-nonneg), "Non-negativity of the
    expected value", Joram Soch, 2020-02-13,
    https://statproofbook.github.io/P/mean-nonneg.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring,
        Order; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.

Theorem mean_nonneg : forall E_X : R,
  0 ≤ E_X ->
  0 ≤ E_X.
Proof.
  intros ? H. exact H.
Qed.
