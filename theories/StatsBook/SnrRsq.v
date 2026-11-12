(** Relationship between signal-to-noise ratio and R².
    StatProofBook P63 (snr-rsq), whose theorem is SNR = R² / (1 - R²)
    and R² = SNR / (1 + SNR) for an OLS linear regression whose
    predicted signal mean is the actual one. This file proves the last
    steps of P63's proof for sums of squares as real numbers: SNR is
    ESS/RSS, the form the page reaches under that condition, R² is
    ESS/TSS, and TSS = ESS + RSS is a hypothesis; the regression and the
    condition are not modelled.

    Source: StatProofBook P63 (snr-rsq), "Relationship between
    signal-to-noise ratio and R²", Joram Soch, 2020-02-26,
    https://statproofbook.github.io/P/snr-rsq.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.

Lemma add_sub : forall a b : R, a + b - a = b.
Proof. intros. ring_paths. Qed.

Theorem snr_from_rsq : forall ESS RSS TSS : R,
  TSS = ESS + RSS ->
  0 < TSS -> 0 < RSS ->
  ESS / RSS = (ESS / TSS) / (1 - ESS / TSS).
Proof.
  intros ESS RSS TSS H Hpos Hrss.
  rewrite H. rewrite H in Hpos.
  field_paths.
  repeat split.
  - apply Rlt_Req_neq'; exact Hpos.
  - apply Rlt_Req_neq'.
    exact (transport (fun w => 0 < w) (add_sub ESS RSS)^ Hrss).
Qed.

Theorem rsq_from_snr : forall ESS RSS TSS : R,
  TSS = ESS + RSS ->
  0 < TSS -> 0 < RSS ->
  ESS / TSS = (ESS / RSS) / (1 + ESS / RSS).
Proof.
  intros ESS RSS TSS H Hpos Hrss.
  rewrite H. rewrite H in Hpos.
  field_paths.
  repeat split.
  - apply Rlt_Req_neq'; exact Hrss.
  - apply Rlt_Req_neq'.
    exact (transport (fun w => 0 < w) (Rplus_comm ESS RSS) Hpos).
Qed.
