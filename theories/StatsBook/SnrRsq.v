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
    Provenance: StatProofBook; module P63 (snr-rsq); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 23 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order.
Local Open Scope hierarchy_scope.

Lemma add_sub `{ua : Univalence} : forall a b : R, a + b - a = b.
Proof. intros. cring_paths. Qed.

Theorem snr_from_rsq `{lem : ExcludedMiddle} `{ua : Univalence} : forall ESS RSS TSS : R,
  TSS = ESS + RSS ->
  0 < TSS -> 0 < RSS ->
  ESS / RSS = (ESS / TSS) / (1 - ESS / TSS).
Proof.
  intros ESS RSS TSS H Hpos Hrss.
  rewrite H. rewrite H in Hpos.
  assert (e : 1 - ESS / (ESS + RSS) = RSS / (ESS + RSS)) by cfield_lra.
  rewrite e. cfield_lra.
Qed.

Theorem rsq_from_snr `{lem : ExcludedMiddle} `{ua : Univalence} : forall ESS RSS TSS : R,
  TSS = ESS + RSS ->
  0 < TSS -> 0 < RSS ->
  ESS / TSS = (ESS / RSS) / (1 + ESS / RSS).
Proof.
  intros ESS RSS TSS H Hpos Hrss.
  rewrite H. rewrite H in Hpos.
  assert (e : 1 + ESS / RSS = (ESS + RSS) / RSS) by cfield_lra.
  rewrite e. cfield_lra.
Qed.
