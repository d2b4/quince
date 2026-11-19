(** Covariance of independent random variables.
    StatProofBook P158 (cov-ind).
    If X and Y are independent, then Cov(X,Y) = 0.
    Uses Cov(X,Y) = E[XY] - E[X]*E[Y]; the moments are real numbers, and
    E[XY] = E[X]*E[Y], which independence gives, is a hypothesis.

    Source: StatProofBook P158 (cov-ind), "Covariance of independent
    random variables", Joram Soch, 2020-09-03,
    https://statproofbook.github.io/P/cov-ind.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem cov_ind : forall E_XY E_X E_Y : R,
  E_XY = E_X * E_Y ->
  cov E_XY E_X E_Y = 0.
Proof.
  intros E_XY E_X E_Y H. unfold cov.
  (* H: E_XY = E_X * E_Y, Goal: E_XY - E_X * E_Y = 0 *)
  transitivity (E_X * E_Y - E_X * E_Y).
  - exact (ap (fun w => w - E_X * E_Y) H).
  - cring_paths.
Qed.

End Classical.
