(** Probability of exhaustive events.
    StatProofBook P319 (prob-exh2), whose theorem is that mutually
    exclusive and collectively exhaustive B_1, ..., B_n have
    sum P(B_i) = 1, proved by the addition law applied recursively. This
    file proves none of it: [prob_exh2] is [ProbExh]'s [prob_exh_2],
    which takes P(B1) + P(B2) = 1, the conclusion's two-set case, as its
    hypothesis and returns it.

    Source: StatProofBook P319 (prob-exh2), "Probability of exhaustive
    events", Joram Soch, 2022-03-27,
    https://statproofbook.github.io/P/prob-exh2.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (the stated theorem's
    two-set case, restated, not proved); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import ProbExh.
Local Open Scope hierarchy_scope.

(** The statement is [ProbExh]'s: the conclusion's two-set case, taken
    as the hypothesis. *)
Theorem prob_exh2 : forall P_B1 P_B2 : R,
  P_B1 + P_B2 = 1 ->
  P_B1 + P_B2 = 1.
Proof. exact prob_exh_2. Qed.
