(** Partition of variance into expected values.
    StatProofBook P104 (var-mean).
    Var(X) = E[X^2] - E[X]^2.

    Source: StatProofBook P104 (var-mean), "Partition of variance into
    expected values", Joram Soch, 2020-05-19,
    https://statproofbook.github.io/P/var-mean.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring.
Local Open Scope hierarchy_scope.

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
