(** Relationship between the signal-to-noise ratio and the maximum
    log-likelihood. SNR = exp(dMLL)^(2/n) - 1, from SNR = R^2 / (1 - R^2)
    and R^2 = 1 - exp(dMLL)^(-2/n); exp(dMLL)^(-2/n) = RSS / TSS is a
    hypothesis.
    StatProofBook P444 (snr-mll).

    Source: StatProofBook P444 (snr-mll), "Relationship between signal-to-noise ratio and maximum log-likelihood", Joram Soch, 2024-03-28,
    https://statproofbook.github.io/P/snr-mll.
    Layer: StatsBook.
    Dependencies: Reals/Axioms, Ring, Order, Inequalities.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
Local Open Scope hierarchy_scope.

Theorem snr_mll : forall ESS RSS TSS exp_dMLL_neg2n : R,
  TSS = ESS + RSS ->
  exp_dMLL_neg2n = RSS / TSS ->
  0 < TSS -> 0 < RSS ->
  ESS / RSS = 1 / exp_dMLL_neg2n - 1.
Proof.
  intros ESS RSS TSS e HT He HTSS HRSS. rewrite He. destruct HT^. field_lra.
Qed.
