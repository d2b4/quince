(** Partition of variance into expected values.
    StatProofBook P104 (var-mean).
    Var(X) = E[X^2] - E[X]^2. *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring.

(** Variance: Var(X) = E[X^2] - E[X]^2. *)
Definition variance (E_X2 E_X : R) : R :=
  E_X2 - E_X * E_X.

(** Centered form of variance after expanding (X - mu)^2
    and applying linearity: E[X^2] - 2*mu*E[X] + mu^2.
    With mu = E[X], this is E[X^2] - 2*E[X]*E[X] + E[X]*E[X]. *)
Definition var_centered (E_X2 E_X : R) : R :=
  E_X2 - 2 * E_X * E_X + E_X * E_X.

Theorem var_mean : forall E_X2 E_X : R,
  var_centered E_X2 E_X = variance E_X2 E_X.
Proof.
  intros. unfold var_centered, variance. ring_paths.
Defined.
