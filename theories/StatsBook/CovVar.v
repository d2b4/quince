(** Self-covariance equals variance.
    StatProofBook P352 (cov-var).
    Cov(X,X) = Var(X), with the moments as real numbers, Cov and Var in
    their partition forms E[XY] - E[X]E[Y] and E[X^2] - E[X]^2, and
    E[X X] given as E[X^2]; not the page's centred definitions.

    Source: StatProofBook P352 (cov-var), "Self-covariance equals
    variance", Joram Soch, 2022-09-26,
    https://statproofbook.github.io/P/cov-var.
    Layer: StatsBook.
    Provenance: StatProofBook; module P352 (cov-var); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 14 upstream lines; mechanical.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** Cov(X,X) = Var(X), since E[X*X] = E[X^2]. *)
Theorem cov_var `{ua : Univalence} : forall E_X2 E_X : R,
  cov E_X2 E_X E_X = variance E_X2 E_X.
Proof.
  intros ? ?. unfold cov, variance. cring_paths.
Qed.
