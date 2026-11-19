(** Probability under statistical independence.
    StatProofBook P241 (prob-ind), whose theorem is that for independent
    statements A and B about random variables, p(A|B) = p(A) and
    p(B|A) = p(B). This file proves P241's computation for probabilities
    as real numbers: independence is the hypothesis P(A,B) = P(A) P(B),
    the conditional probability is the ratio [cond_prob], and
    P(B) <> 0, P(A) <> 0, which the page's division leaves implicit, are
    hypotheses.

    Source: StatProofBook P241 (prob-ind), "Probability under
    statistical independence", Joram Soch, 2021-07-23,
    https://statproofbook.github.io/P/prob-ind.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem for probabilities as real numbers); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibRatios.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem prob_ind_A : forall P_A P_B P_AB : R,
  P_AB = P_A * P_B ->
  P_B <> 0 ->
  cond_prob P_AB P_B = P_A.
Proof.
  intros ? ? ? H H0. unfold cond_prob. rewrite H. cfield_paths.
  exact H0.
Qed.

Theorem prob_ind_B : forall P_A P_B P_AB : R,
  P_AB = P_A * P_B ->
  P_A <> 0 ->
  cond_prob P_AB P_A = P_B.
Proof.
  intros ? ? ? H H0. unfold cond_prob. rewrite H. cfield_paths.
  exact H0.
Qed.

End Classical.
