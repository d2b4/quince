(** Partition of variance into expected values.
    StatProofBook P104 (var-mean).
    Var(X) = E[X^2] - E[X]^2.

    Source: StatProofBook P104 (var-mean), "Partition of variance into
    expected values", Joram Soch, 2020-05-19,
    https://statproofbook.github.io/P/var-mean.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring;
        StatsBook StatsLibCov, MomcentSecond; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring.
From Quince.StatsBook Require Import StatsLibCov MomcentSecond.
Local Open Scope hierarchy_scope.

(** Var(X) = E[X^2] - E[X]^2 ([StatsLibCov]'s [variance]) is the
    expansion of E[(X - mu)^2] ([var_centered]); the statement is
    [MomcentSecond]'s. *)
Theorem var_mean : forall E_X2 E_X : R,
  var_centered E_X2 E_X = variance E_X2 E_X.
Proof. exact momcent_2nd. Qed.
