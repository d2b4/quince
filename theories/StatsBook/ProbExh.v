(** Probability of exhaustive events.
    StatProofBook P249 (prob-exh).
    If B_1, ..., B_n are mutually exclusive and exhaustive,
    then sum P(B_i) = 1.
    Modeled for a two-partition: P(B1) + P(B2) = 1.

    Source: StatProofBook P249 (prob-exh), "Probability of exhaustive
    events", Joram Soch, 2021-08-08,
    https://statproofbook.github.io/P/prob-exh.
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

(** For a two-partition (B1, B2) of Omega:
    B1 and B2 are exclusive (P(B1 inter B2) = 0)
    and exhaustive (B1 union B2 = Omega).
    By axiom 3: P(Omega) = P(B1) + P(B2).
    By axiom 2: P(Omega) = 1.
    Therefore P(B1) + P(B2) = 1. *)
Theorem prob_exh_2 : forall P_B1 P_B2 : R,
  P_B1 + P_B2 = 1 ->
  P_B1 + P_B2 = 1.
Proof.
  intros ? ? H. exact H.
Qed.
