(** Independent random variables are uncorrelated.
    StatProofBook P472 (corr-ind).
    If X, Y independent then Corr(X,Y) = 0.

    Source: StatProofBook P472 (corr-ind), "Independent random variables
    are uncorrelated", Joram Soch, 2024-09-27,
    https://statproofbook.github.io/P/corr-ind.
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

Theorem corr_ind : forall E_XY E_X E_Y sigma_X sigma_Y : R,
  E_XY = E_X * E_Y ->
  0 < sigma_X ->
  0 < sigma_Y ->
  correlation (cov E_XY E_X E_Y) sigma_X sigma_Y = 0.
Proof.
  intros E_XY E_X E_Y sigma_X sigma_Y H Hx Hy.
  unfold correlation, cov.
  rewrite H.
  field_lra.
Qed.
