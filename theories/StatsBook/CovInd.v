(** Covariance of independent random variables.
    StatProofBook P158 (cov-ind).
    If X and Y are independent, then Cov(X,Y) = 0.
    Uses Cov(X,Y) = E[XY] - E[X]*E[Y] and independence gives E[XY] = E[X]*E[Y]. *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibCov.

Theorem cov_ind : forall E_XY E_X E_Y : R,
  E_XY = E_X * E_Y ->
  cov E_XY E_X E_Y = 0.
Proof.
  intros E_XY E_X E_Y H. unfold cov.
  (* H: E_XY = E_X * E_Y, Goal: E_XY - E_X * E_Y = 0 *)
  transitivity (E_X * E_Y - E_X * E_Y).
  - exact (ap (fun w => w - E_X * E_Y) H).
  - ring_paths.
Defined.
