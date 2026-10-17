(** Relationship between the F-statistic and the maximum log-likelihood.
    F = (exp(dMLL)^(2/n) - 1) * (n - p) / (p - p0). The step
    exp(dMLL)^(2/n) = RSS0 / RSS is a hypothesis, as fractional powers
    are not available.
    StatProofBook P443 (fstat-mll).

    Source: StatProofBook P443 (fstat-mll), "Relationship between F-statistic and maximum log-likelihood", Joram Soch, 2024-03-28,
    https://statproofbook.github.io/P/fstat-mll.
    Layer: StatsBook.
    Dependencies: Reals/Axioms, Ring, Order, Inequalities.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
Local Open Scope hierarchy_scope.

Theorem fstat_mll : forall RSS RSS0 n p p0 exp_dMLL_2n : R,
  exp_dMLL_2n = RSS0 / RSS ->
  0 < RSS -> 0 < n - p -> 0 < p - p0 ->
  (exp_dMLL_2n - 1) * ((n - p) / (p - p0)) =
    ((RSS0 - RSS) / (p - p0)) / (RSS / (n - p)).
Proof.
  intros RSS RSS0 n p p0 e He H1 H2 H3. rewrite He. field_lra.
Qed.
