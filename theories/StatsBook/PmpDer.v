(** Derivation of the posterior model probability.
    p(m_i|y) = p(y|m_i)*p(m_i) / sum_j p(y|m_j)*p(m_j).
    StatProofBook P139 (pmp-der), for M models, by Bayes' theorem and
    the laws of marginal and conditional probability. This file has two
    models, the probabilities real numbers, the posterior written as
    p(y|m_1) p(m_1) / p(y) (Bayes' theorem, not proved here) and
    p(y) = p(y|m_1) p(m_1) + p(y|m_2) p(m_2) a hypothesis; it proves
    only the substitution of that sum.

    Source: StatProofBook P139 (pmp-der), "Derivation of the posterior
    model probability", Joram Soch, 2020-07-28,
    https://statproofbook.github.io/P/pmp-der.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the last substitution of the stated theorem's proof, for two models);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem pmp_der : forall py_1 py_2 pm_1 pm_2 py : R,
  py = py_1 * pm_1 + py_2 * pm_2 ->
  0 < py ->
  py_1 * pm_1 / py = py_1 * pm_1 / (py_1 * pm_1 + py_2 * pm_2).
Proof.
  intros py_1 py_2 pm_1 pm_2 py H Hpos.
  rewrite H. reflexivity.
Qed.

End Classical.
