(** Range of probability.
    StatProofBook P246 (prob-range), whose theorem is 0 <= p(E) <= 1 for
    an event E. This file proves the last step of P246's proof for
    probabilities as real numbers: from 0 <= P(E) and 0 <= P(Ec) (the
    first axiom) and P(E) + P(Ec) = 1 (the probability of the
    complement), hypotheses here, it concludes 0 <= P(E) <= 1.

    Source: StatProofBook P246 (prob-range), "Range of probability",
    Joram Soch, 2021-07-30, https://statproofbook.github.io/P/prob-
    range.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Order.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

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

End Classical.
