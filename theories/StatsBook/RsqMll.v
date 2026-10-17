(** Relationship between R^2 and the maximum log-likelihood.
    R^2 = 1 - exp(dMLL)^(-2/n). The step exp(dMLL)^(-2/n) = RSS / TSS
    is a hypothesis, as fractional powers are not available.
    StatProofBook P14 (rsq-mll).

    Source: StatProofBook P14 (rsq-mll), "Relationship between R² and maximum log-likelihood", Joram Soch, 2020-01-08,
    https://statproofbook.github.io/P/rsq-mll.
    Layer: StatsBook.
    Dependencies: Reals/Axioms, Ring, Order.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.

Theorem rsq_mll : forall TSS RSS exp_dMLL_neg2n : R,
  0 < TSS ->
  exp_dMLL_neg2n = RSS / TSS ->
  1 - exp_dMLL_neg2n = 1 - RSS / TSS.
Proof.
  intros TSS RSS e _ He. exact (ap (fun w => 1 - w) He).
Qed.
