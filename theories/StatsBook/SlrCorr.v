(** Relationship between correlation coefficient and slope estimate in SLR.
    StatProofBook P279 (slr-corr), whose theorem is
    r_xy = (s_x / s_y) * beta1_hat for the OLS slope of a simple linear
    regression. This file proves P279's computation for real numbers:
    the OLS slope beta1_hat = s_xy / s_x^2 (StatProofBook P/slr-ols) and
    s_xy = s_x r_xy s_y (P/cov-corr, for samples) are hypotheses, with
    s_x, s_y > 0; no data or regression is modelled.

    Source: StatProofBook P279 (slr-corr), "Relationship between correlation
    coefficient and slope estimate in simple linear regression", Joram Soch,
    2021-10-27, https://statproofbook.github.io/P/slr-corr.
    Layer: StatsBook.
    Provenance: StatProofBook; module P279 (slr-corr); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 16 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem's algebra); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order.
Local Open Scope hierarchy_scope.

Theorem slr_corr `{lem : ExcludedMiddle} `{ua : Univalence}
  : forall (r_xy s_x s_y s_xy beta1_hat : R),
  0 < s_x -> 0 < s_y ->
  beta1_hat = s_xy / (s_x * s_x) ->
  s_xy = s_x * r_xy * s_y ->
  r_xy = (s_x / s_y) * beta1_hat.
Proof.
  intros r_xy s_x s_y s_xy beta1_hat Hsx Hsy Hbeta Hsxy.
  rewrite Hbeta, Hsxy. cfield_lra.
Qed.
