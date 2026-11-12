(** Law of total probability.
    StatProofBook P248 (prob-tot), whose theorem is
    p(A) = sum_i p(A ∩ B_i) for a finite or countably infinite partition
    B_1, B_2, ... of the sample space. This file proves none of it:
    [prob_tot] takes the two-set case P(A) = P(A ∩ B) + P(A ∩ Bc) as
    its hypothesis and returns it.

    Source: StatProofBook P248 (prob-tot), "Law of total probability",
    Joram Soch, 2021-08-08, https://statproofbook.github.io/P/prob-tot.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (the stated theorem's
    two-set case, restated, not proved); see the LICENSE file in this directory and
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
