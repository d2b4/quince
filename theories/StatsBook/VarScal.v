(** Scaling of the variance upon multiplication with a constant.
    StatProofBook P127 (var-scal).
    Var(aX) = a^2 * Var(X). *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring.
From Quince.StatsBook Require Import StatsLibCov.

Theorem var_scal : forall E_X2 E_X a : R,
  variance (a * a * E_X2) (a * E_X) = a * a * variance E_X2 E_X.
Proof.
  intros. unfold variance. ring_paths.
Defined.
