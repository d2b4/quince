(** Log family evidences in terms of log model evidences.
    LFE(f) = ln(sum_i exp(LME_i) * p(m_i|f)).
    StatProofBook P65 (lfe-lme), for M models in F families. This file
    has two models in one family, the probabilities real numbers, and
    the log family evidence written as
    ln(p(y|m_1) p(m_1|f) + p(y|m_2) p(m_2|f)), which P65's proof
    reaches by the law of marginal probability (not proved here); it
    proves the last step, the substitution p(y|m_i) = exp(LME(m_i)).

    Source: StatProofBook P65 (lfe-lme), "Log family evidences in terms of log model evidences", Joram Soch, 2020-02-27,
    https://statproofbook.github.io/P/lfe-lme.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the last step of the stated theorem's proof, for two models);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Exp Ln.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem lfe_lme : forall py_1 py_2 p1 p2 LME_1 LME_2 : R,
  py_1 = exp LME_1 -> py_2 = exp LME_2 ->
  0 < py_1 * p1 + py_2 * p2 ->
  ln (py_1 * p1 + py_2 * p2) = ln (exp LME_1 * p1 + exp LME_2 * p2).
Proof.
  intros py_1 py_2 p1 p2 LME_1 LME_2 H1 H2 _.
  exact (ap011 (fun a b => ln (a * p1 + b * p2)) H1 H2).
Qed.

End Classical.
