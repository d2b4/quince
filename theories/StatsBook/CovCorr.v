(** Relationship between covariance and correlation.
    StatProofBook P119 (cov-corr).
    Cov(X,Y) = rho(X,Y) * sigma_X * sigma_Y.

    Source: StatProofBook P119 (cov-corr), "Relationship between
    covariance and correlation", Joram Soch, 2020-06-02,
    https://statproofbook.github.io/P/cov-corr.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring,
        Order; StatsBook StatsLibCov; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

Theorem cov_corr : forall Cov_XY sigma_X sigma_Y : R,
  0 < sigma_X -> 0 < sigma_Y ->
  Cov_XY = correlation Cov_XY sigma_X sigma_Y * sigma_X * sigma_Y.
Proof.
  intros Cov_XY sigma_X sigma_Y Hx Hy.
  unfold correlation. field_lra.
Qed.
