(** Posterior model probabilities in terms of Bayes factors.
    p(m_i|y) = BF_{i,0} * alpha_i / sum_j(BF_{j,0} * alpha_j)
    where BF_{i,0} = p(y|m_i)/p(y|m_0) and alpha_i = p(m_i)/p(m_0).
    StatProofBook P74 (pmp-bf) is for M models besides m_0. This file
    has two, the evidences and priors real numbers, and the posterior
    p(m_i|y) written as P139's formula
    p(y|m_i) p(m_i) / sum_j p(y|m_j) p(m_j), the first step of P74's
    proof (not proved here); it proves the rest, the cancellation of
    p(y|m_0) p(m_0).

    Source: StatProofBook P74 (pmp-bf), "Posterior model probabilities
    in terms of Bayes factors", Joram Soch, 2020-03-03,
    https://statproofbook.github.io/P/pmp-bf.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem's proof after its first step, for two models);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem pmp_bf : forall py_1 py_2 pm_1 pm_2 py_0 pm_0 : R,
  0 < py_0 -> 0 < pm_0 ->
  0 < py_1 * pm_1 + py_2 * pm_2 ->
  py_1 * pm_1 / (py_1 * pm_1 + py_2 * pm_2) =
    (py_1 / py_0) * (pm_1 / pm_0) /
    ((py_1 / py_0) * (pm_1 / pm_0) + (py_2 / py_0) * (pm_2 / pm_0)).
Proof.
  intros.
  assert (e : py_1 / py_0 * (pm_1 / pm_0) + py_2 / py_0 * (pm_2 / pm_0)
              = (py_1 * pm_1 + py_2 * pm_2) / (py_0 * pm_0)) by cfield_lra.
  rewrite e. cfield_lra.
Qed.

End Classical.
