(** Self-covariance equals variance.
    StatProofBook P352 (cov-var).
    Cov(X,X) = Var(X). *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibCov.

(** Cov(X,X) = Var(X), since E[X*X] = E[X^2]. *)
Theorem cov_var : forall E_X2 E_X : R,
  cov E_X2 E_X E_X = variance E_X2 E_X.
Proof.
  intros ? ?. unfold cov, variance. ring_paths.
Defined.
