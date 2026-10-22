(** Relationship between correlation coefficient and slope estimate in SLR.
    StatProofBook P279 (slr-corr).
    r_xy = (s_x / s_y) * beta1_hat.

    Source: StatProofBook P279 (slr-corr), "Relationship between correlation
    coefficient and slope estimate in simple linear regression", Joram Soch,
    2021-10-27, https://statproofbook.github.io/P/slr-corr.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring,
        Order; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.

Theorem slr_corr : forall (r_xy s_x s_y s_xy beta1_hat : R),
  0 < s_x -> 0 < s_y ->
  beta1_hat = s_xy / (s_x * s_x) ->
  s_xy = s_x * r_xy * s_y ->
  r_xy = (s_x / s_y) * beta1_hat.
Proof.
  intros r_xy s_x s_y s_xy beta1_hat Hsx Hsy Hbeta Hsxy.
  rewrite Hbeta, Hsxy. field_lra.
Qed.
