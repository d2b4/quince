(** Relationship between covariance and correlation.
    StatProofBook P119 (cov-corr).
    Cov(X,Y) = rho(X,Y) * sigma_X * sigma_Y, with the covariance and the
    standard deviations as real numbers.

    Source: StatProofBook P119 (cov-corr), "Relationship between
    covariance and correlation", Joram Soch, 2020-06-02,
    https://statproofbook.github.io/P/cov-corr.
    Layer: StatsBook.
    Provenance: StatProofBook; module P119 (cov-corr); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 19 upstream lines; mechanical.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

Theorem cov_corr `{lem : ExcludedMiddle} `{ua : Univalence} : forall Cov_XY sigma_X sigma_Y : R,
  0 < sigma_X -> 0 < sigma_Y ->
  Cov_XY = correlation Cov_XY sigma_X sigma_Y * sigma_X * sigma_Y.
Proof.
  intros Cov_XY sigma_X sigma_Y Hx Hy.
  unfold correlation. cfield_lra.
Qed.
