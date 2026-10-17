(** Derivation of the log Bayes factor.
    LBF_12 = ln(p(y|m1) / p(y|m2)): with equal priors the posterior
    odds reduce to the evidence ratio, and the log Bayes factor is its
    logarithm.
    StatProofBook P137 (lbf-der).

    Source: StatProofBook P137 (lbf-der), "Derivation of the log Bayes factor", Joram Soch, 2020-07-22,
    https://statproofbook.github.io/P/lbf-der.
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

(** With equal priors p(m1) = p(m2), the posterior odds
    p(m1|y) / p(m2|y) = BF * (p(m1) / p(m2)) reduce to
    BF = p(y|m1) / p(y|m2), and LBF = ln BF. *)
Definition bayes_factor (py_m1 py_m2 : R) : R := py_m1 / py_m2.

Example bayes_factor_unfold (a b : R) : bayes_factor a b = a / b := idpath.

Theorem lbf_der : forall py_m1 py_m2 : R,
  0 < py_m1 -> 0 < py_m2 ->
  ln (bayes_factor py_m1 py_m2) = ln py_m1 - ln py_m2.
Proof.
  intros py_m1 py_m2 H1 H2. exact (ln_div py_m1 py_m2 H1 H2).
Qed.
