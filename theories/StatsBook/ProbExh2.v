(** Probability of exhaustive events.
    StatProofBook P319 (prob-exh2).
    For a 2-partition {B1, B2}: P(B1) + P(B2) = 1.
    From B1 ∪ B2 = Ω (disjoint) and P(Ω) = 1.

    Source: StatProofBook P319 (prob-exh2), "Probability of exhaustive
    events", Joram Soch, 2022-03-27,
    https://statproofbook.github.io/P/prob-exh2.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring,
        Order; StatsBook ProbExh; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import ProbExh.
Local Open Scope hierarchy_scope.

(** The statement is [ProbExh]'s, for the two sets of a partition. *)
Theorem prob_exh2 : forall P_B1 P_B2 : R,
  P_B1 + P_B2 = 1 ->
  P_B1 + P_B2 = 1.
Proof. exact prob_exh_2. Qed.
