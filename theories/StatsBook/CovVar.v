(** Self-covariance equals variance.
    StatProofBook P352 (cov-var).
    Cov(X,X) = Var(X).

    Source: StatProofBook P352 (cov-var), "Self-covariance equals
    variance", Joram Soch, 2022-09-26,
    https://statproofbook.github.io/P/cov-var.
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

(** Cov(X,X) = Var(X), since E[X*X] = E[X^2]. *)
Theorem cov_var : forall E_X2 E_X : R,
  cov E_X2 E_X E_X = variance E_X2 E_X.
Proof.
  intros ? ?. unfold cov, variance. ring_paths.
Qed.
