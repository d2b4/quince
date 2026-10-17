(** Probability under statistical independence.
    StatProofBook P241 (prob-ind).
    If A and B are independent (P(A,B) = P(A)*P(B)),
    then P(A|B) = P(A) and P(B|A) = P(B).

    Source: StatProofBook P241 (prob-ind), "Probability under
    statistical independence", Joram Soch, 2021-07-23,
    https://statproofbook.github.io/P/prob-ind.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.

Definition cond_prob_ind (P_AB P_B : R) : R := P_AB / P_B.

Theorem prob_ind_A : forall P_A P_B P_AB : R,
  P_AB = P_A * P_B ->
  P_B <> 0 ->
  cond_prob_ind P_AB P_B = P_A.
Proof.
  intros ? ? ? H H0. unfold cond_prob_ind. rewrite H. field_paths.
  intro Heq. apply (Empty_False). apply H0. exact (Req_paths _ _ Heq).
Defined.

Theorem prob_ind_B : forall P_A P_B P_AB : R,
  P_AB = P_A * P_B ->
  P_A <> 0 ->
  cond_prob_ind P_AB P_A = P_B.
Proof.
  intros ? ? ? H H0. unfold cond_prob_ind. rewrite H. field_paths.
  intro Heq. apply (Empty_False). apply H0. exact (Req_paths _ _ Heq).
Defined.
