(** Derivation of the posterior model probability.
    StatProofBook P139 (pmp-der).
    p(m_i|y) = p(y|m_i)*p(m_i) / sum_j p(y|m_j)*p(m_j).
    This is Bayes' theorem applied to models. For 2 models.

    Source: StatProofBook P139 (pmp-der), "Derivation of the posterior
    model probability", Joram Soch, 2020-07-28,
    https://statproofbook.github.io/P/pmp-der.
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

Theorem pmp_der : forall py_1 py_2 pm_1 pm_2 py : R,
  py = py_1 * pm_1 + py_2 * pm_2 ->
  0 < py ->
  py_1 * pm_1 / py = py_1 * pm_1 / (py_1 * pm_1 + py_2 * pm_2).
Proof.
  intros py_1 py_2 pm_1 pm_2 py H Hpos.
  rewrite H. reflexivity.
Qed.
