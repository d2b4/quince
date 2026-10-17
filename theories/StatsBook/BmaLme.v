(** Bayesian model averaging in terms of log model evidences.
    p(theta|y) = sum_i p(theta|y,m_i) * exp(LME_i) * p(m_i) / S with
    S = sum_j exp(LME_j) * p(m_j); combines bma-der and pmp-lme, for
    two models.
    StatProofBook P67 (bma-lme).

    Source: StatProofBook P67 (bma-lme), "Bayesian model averaging in terms of log model evidences", Joram Soch, 2020-02-27,
    https://statproofbook.github.io/P/bma-lme.
    Layer: StatsBook.
    Dependencies: Reals/Axioms, Ring, Order, Inequalities;
    Analysis/Exp, Ln.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Analysis Require Import Exp Ln.
Local Open Scope hierarchy_scope.

Theorem bma_lme : forall p1 p2 LME_1 LME_2 pm_1 pm_2 : R,
  0 < exp LME_1 * pm_1 + exp LME_2 * pm_2 ->
  p1 * (exp LME_1 * pm_1 / (exp LME_1 * pm_1 + exp LME_2 * pm_2)) +
  p2 * (exp LME_2 * pm_2 / (exp LME_1 * pm_1 + exp LME_2 * pm_2)) =
    (p1 * exp LME_1 * pm_1 + p2 * exp LME_2 * pm_2) /
    (exp LME_1 * pm_1 + exp LME_2 * pm_2).
Proof.
  intros. field_lra.
Qed.
