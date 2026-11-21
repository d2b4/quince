(** Bayesian model averaging in terms of log model evidences, two
    models: the right-hand side of P67,
    sum_i p(theta|y,m_i) * exp(LME_i) * p(m_i) / S with
    S = sum_j exp(LME_j) * p(m_j), is
    (sum_i p(theta|y,m_i) * exp(LME_i) * p(m_i)) / S, an identity of
    real numbers. P67's theorem, that p(theta|y) is that sum for M
    models, combining bma-der and pmp-lme, is not proved here.
    StatProofBook P67 (bma-lme).

    Source: StatProofBook P67 (bma-lme), "Bayesian model averaging in terms of log model evidences", Joram Soch, 2020-02-27,
    https://statproofbook.github.io/P/bma-lme.
    Layer: StatsBook.
    Provenance: StatProofBook; module P67 (bma-lme); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 18 upstream lines; mechanical.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    an identity in the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Exp Ln.
Local Open Scope hierarchy_scope.

Theorem bma_lme `{lem : ExcludedMiddle} `{ua : Univalence} : forall p1 p2 LME_1 LME_2 pm_1 pm_2 : R,
  0 < exp LME_1 * pm_1 + exp LME_2 * pm_2 ->
  p1 * (exp LME_1 * pm_1 / (exp LME_1 * pm_1 + exp LME_2 * pm_2)) +
  p2 * (exp LME_2 * pm_2 / (exp LME_1 * pm_1 + exp LME_2 * pm_2)) =
    (p1 * exp LME_1 * pm_1 + p2 * exp LME_2 * pm_2) /
    (exp LME_1 * pm_1 + exp LME_2 * pm_2).
Proof.
  intros. cfield_lra.
Qed.
