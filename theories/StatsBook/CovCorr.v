(** Relationship between covariance and correlation.
    StatProofBook P119 (cov-corr).
    Cov(X,Y) = rho(X,Y) * sigma_X * sigma_Y. *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibCov.

Theorem cov_corr : forall Cov_XY sigma_X sigma_Y : R,
  0 < sigma_X -> 0 < sigma_Y ->
  Cov_XY = correlation Cov_XY sigma_X sigma_Y * sigma_X * sigma_Y.
Proof.
  intros Cov_XY sigma_X sigma_Y Hx Hy.
  unfold correlation. field_lra.
Defined.
