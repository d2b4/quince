(** Boole's inequality.
    StatProofBook P483 (bool-ineq).
    P(A ∪ B) <= P(A) + P(B).

    Source: StatProofBook P483 (bool-ineq), "Boole's inequality", Joram
    Soch, 2025-01-10, https://statproofbook.github.io/P/bool-ineq.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring,
        Order, Inequalities; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
Local Open Scope hierarchy_scope.

Theorem bool_ineq : forall P_A P_B P_AB P_AuB : R,
  P_AuB = P_A + P_B - P_AB ->
  0 ≤ P_AB ->
  P_AuB ≤ P_A + P_B.
Proof.
  intros P_A P_B P_AB P_AuB H_eq H_AB.
  refine (transport (fun w => w ≤ P_A + P_B) H_eq^ _).
  apply (Rminus_le_self (P_A + P_B) P_AB H_AB).
Qed.
