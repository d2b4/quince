(** Probability of the empty set.
    P(empty) = 0.
    StatProofBook P244 (prob-emp), proved there from countable
    additivity and the finiteness of probabilities. This file models no
    event: the probabilities are real numbers, finite additivity for A
    and the empty set, P(A) = P(A) + P(empty), is a hypothesis, and
    what is proved is that P(empty) = 0 follows from it, a route other
    than P244's.

    Source: StatProofBook P244 (prob-emp), "Probability of the empty
    set", Joram Soch, 2021-07-30,
    https://statproofbook.github.io/P/prob-emp.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem from finite additivity taken as a hypothesis);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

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
  - cring_paths.
  - transitivity (- P_A + P_A).
    + exact H1.
    + cring_paths.
Qed.

End Classical.
