(** Probability of the empty set.
    StatProofBook P244 (prob-emp).
    P(empty) = 0.
    From finite additivity: A and empty are disjoint, A ∪ empty = A,
    so P(A) = P(A) + P(empty), hence P(empty) = 0.

    Source: StatProofBook P244 (prob-emp), "Probability of the empty
    set", Joram Soch, 2021-07-30,
    https://statproofbook.github.io/P/prob-emp.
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

Theorem prob_emp : forall P_A P_empty : R,
  P_A = P_A + P_empty ->
  P_empty = 0.
Proof.
  intros P_A P_empty H.
  (* H: P_A = P_A + P_empty, Goal: P_empty = 0 *)
  (* Strategy: P_empty = 0 + P_empty = (-P_A + P_A) + P_empty
               = -P_A + (P_A + P_empty) [by H] = -P_A + P_A = 0 *)
  assert (H1 : - P_A + (P_A + P_empty) = - P_A + P_A).
  { exact (ap (fun w => - P_A + w) H^). }
  transitivity (- P_A + (P_A + P_empty)).
  - ring_paths.
  - transitivity (- P_A + P_A).
    + exact H1.
    + ring_paths.
Qed.
