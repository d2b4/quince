(** Symmetry of the covariance.
    StatProofBook P353 (cov-symm).
    Cov(X,Y) = Cov(Y,X). *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibCov.

(** Cov(X,Y) = Cov(Y,X) since E[XY] = E[YX] and multiplication commutes. *)
Theorem cov_symm : forall E_XY E_X E_Y : R,
  cov E_XY E_X E_Y = cov E_XY E_Y E_X.
Proof.
  intros ? ? ?. unfold cov. ring_paths.
Defined.
