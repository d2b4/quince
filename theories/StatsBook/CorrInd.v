(** Independent random variables are uncorrelated.
    StatProofBook P472 (corr-ind).
    If X, Y independent then Corr(X,Y) = 0. The moments are real
    numbers, independence is replaced by its consequence
    E[XY] = E[X] E[Y] as a hypothesis, and the standard deviations are
    positive.

    Source: StatProofBook P472 (corr-ind), "Independent random variables
    are uncorrelated", Joram Soch, 2024-09-27,
    https://statproofbook.github.io/P/corr-ind.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem corr_ind : forall E_XY E_X E_Y sigma_X sigma_Y : R,
  E_XY = E_X * E_Y ->
  0 < sigma_X ->
  0 < sigma_Y ->
  correlation (cov E_XY E_X E_Y) sigma_X sigma_Y = 0.
Proof.
  intros E_XY E_X E_Y sigma_X sigma_Y H Hx Hy.
  unfold correlation, cov.
  rewrite H.
  cfield_lra.
Qed.

End Classical.
