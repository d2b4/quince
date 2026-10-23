(** Range of probability.
    StatProofBook P246 (prob-range).
    0 <= P(E) <= 1.

    Source: StatProofBook P246 (prob-range), "Range of probability",
    Joram Soch, 2021-07-30, https://statproofbook.github.io/P/prob-
    range.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Derived, Ring,
        Order; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order.
Local Open Scope hierarchy_scope.

Theorem prob_range : forall P_E P_Ec : R,
  0 ≤ P_E ->
  P_E + P_Ec = 1 ->
  0 ≤ P_Ec ->
  (0 ≤ P_E) * (P_E ≤ 1).
Proof.
  intros P_E P_Ec H_nonneg H_sum H_nonneg_c.
  split.
  - exact H_nonneg.
  - (* P_E ≤ P_E + P_Ec = 1 *)
    destruct (Rle_plus_nonneg P_E P_Ec H_nonneg_c) as [Hlt | Heq].
    + left. destruct H_sum. exact Hlt.
    + right. exact (Heq @ H_sum).
Qed.
