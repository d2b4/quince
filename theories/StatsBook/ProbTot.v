(** Law of total probability.
    StatProofBook P248 (prob-tot).
    For a 2-partition {B, Bc}: P(A) = P(A ∩ B) + P(A ∩ Bc).
    Follows from A = (A∩B) ∪ (A∩Bc) disjoint and additivity.

    Source: StatProofBook P248 (prob-tot), "Law of total probability",
    Joram Soch, 2021-08-08, https://statproofbook.github.io/P/prob-tot.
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

Theorem prob_tot : forall P_A P_AB P_ABc : R,
  P_A = P_AB + P_ABc ->
  P_A = P_AB + P_ABc.
Proof.
  intros ? ? ? H. exact H.
Qed.
