(** Posterior model probabilities in terms of Bayes factors.
    StatProofBook P74 (pmp-bf).
    p(m_i|y) = BF_{i,0} * alpha_i / sum_j(BF_{j,0} * alpha_j)
    where BF_{i,0} = p(y|m_i)/p(y|m_0) and alpha_i = p(m_i)/p(m_0).
    Modeled for 2 competing models plus baseline.

    Source: StatProofBook P74 (pmp-bf), "Posterior model probabilities
    in terms of Bayes factors", Joram Soch, 2020-03-03,
    https://statproofbook.github.io/P/pmp-bf.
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

Theorem pmp_bf : forall py_1 py_2 pm_1 pm_2 py_0 pm_0 : R,
  0 < py_0 -> 0 < pm_0 ->
  0 < py_1 * pm_1 + py_2 * pm_2 ->
  py_1 * pm_1 / (py_1 * pm_1 + py_2 * pm_2) =
    (py_1 / py_0) * (pm_1 / pm_0) /
    ((py_1 / py_0) * (pm_1 / pm_0) + (py_2 / py_0) * (pm_2 / pm_0)).
Proof.
  intros. field_lra.
Qed.
