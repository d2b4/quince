(** Derivation of the log Bayes factor.
    LBF_12 = ln(p(y|m1) / p(y|m2)).
    StatProofBook P137 (lbf-der), whose proof derives
    BF_12 = p(y|m1) / p(y|m2) from the posterior odds with equal
    priors. That derivation is not proved here: the Bayes factor is the
    definition [bayes_factor], the evidence ratio, of positive real
    numbers, and what is proved is that its logarithm splits,
    ln BF_12 = ln p(y|m1) - ln p(y|m2).

    Source: StatProofBook P137 (lbf-der), "Derivation of the log Bayes factor", Joram Soch, 2020-07-22,
    https://statproofbook.github.io/P/lbf-der.
    Layer: StatsBook.
    Provenance: StatProofBook; module P137 (lbf-der); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 23 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem's formula, the Bayes factor a definition);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.StatsBook Require Import StatsLibRatios.
From Quince.Analysis Require Import Exp Ln.
Local Open Scope hierarchy_scope.

(** P137's proof reduces the posterior odds
    p(m1|y) / p(m2|y) = BF * (p(m1) / p(m2)) with equal priors to
    BF = p(y|m1) / p(y|m2); here that ratio is the definition
    [bayes_factor] of [StatsLibRatios], and its logarithm splits. *)
Theorem lbf_der `{lem : ExcludedMiddle} `{ua : Univalence} : forall py_m1 py_m2 : R,
  0 < py_m1 -> 0 < py_m2 ->
  ln (bayes_factor py_m1 py_m2) = ln py_m1 - ln py_m2.
Proof.
  intros py_m1 py_m2 H1 H2. exact (ln_div py_m1 py_m2 H1 H2).
Qed.
