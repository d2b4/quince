(** Bayes' rule.
    StatProofBook P12 (bayes-rule).
    P(A|B) = P(B|A) * P(A) / P(B), derived from the definition
    of conditional probability P(X|Y) = P(X ∩ Y) / P(Y).

    Source: StatProofBook P12 (bayes-rule), "Bayes' rule", Joram Soch,
    2020-01-06, https://statproofbook.github.io/P/bayes-rule.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring,
        Order; StatsBook StatsLibRatios; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibRatios.
Local Open Scope hierarchy_scope.

(** Bayes' rule: P(A|B) = P(B|A) * P(A) / P(B). *)
Theorem bayes_rule : forall (P_AB P_A P_B : R),
  0 < P_A -> 0 < P_B ->
  cond_prob P_AB P_B = cond_prob P_AB P_A * P_A / P_B.
Proof.
  intros P_AB P_A P_B HA HB.
  unfold cond_prob. field_lra.
Qed.
