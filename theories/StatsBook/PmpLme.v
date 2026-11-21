(** Posterior model probabilities in terms of log model evidences.
    p(m_i|y) = exp(LME_i) * p(m_i) / sum_j exp(LME_j) * p(m_j), from
    p(y|m_i) = exp(LME(m_i)) and the posterior model probability
    formula; for two models.
    StatProofBook P66 (pmp-lme).

    Source: StatProofBook P66 (pmp-lme), "Posterior model probabilities in terms of log model evidences", Joram Soch, 2020-02-27,
    https://statproofbook.github.io/P/pmp-lme.
    Layer: StatsBook.
    Provenance: StatProofBook; module P66 (pmp-lme); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 16 upstream lines; mechanical.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Exp Ln.
Local Open Scope hierarchy_scope.

Theorem pmp_lme `{lem : ExcludedMiddle} `{ua : Univalence}
  : forall LME_1 LME_2 pm_1 pm_2 py_1 py_2 : R,
  py_1 = exp LME_1 -> py_2 = exp LME_2 ->
  0 < py_1 * pm_1 + py_2 * pm_2 ->
  py_1 * pm_1 / (py_1 * pm_1 + py_2 * pm_2) =
    exp LME_1 * pm_1 / (exp LME_1 * pm_1 + exp LME_2 * pm_2).
Proof.
  intros LME_1 LME_2 pm_1 pm_2 py_1 py_2 H1 H2 _.
  exact (ap011 (fun a b => a * pm_1 / (a * pm_1 + b * pm_2)) H1 H2).
Qed.
