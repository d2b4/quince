(** Law of total covariance.
    StatProofBook P293 (cov-tot).
    Cov(X,Y) = E[Cov(X,Y|Z)] + Cov(E[X|Z], E[Y|Z]).
    Analogous to var-tot.

    Source: StatProofBook P293 (cov-tot), "Law of total covariance",
    Joram Soch, 2021-11-26, https://statproofbook.github.io/P/cov-tot.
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

(** Model:
    - E_CovXYZ = E[Cov(X,Y|Z)]
    - E_EXYZ_EYZZ = E[E[X|Z]*E[Y|Z]]
    - E_EXZ = E[E[X|Z]], E_EYZ = E[E[Y|Z]]
    Tower property: E[X] = E_EXZ, E[Y] = E_EYZ,
                    E[XY] = E_CovXYZ + E_EXYZ_EYZZ *)
Theorem cov_tot : forall E_XY E_X E_Y E_CovXYZ E_EXYZ_EYZZ E_EXZ E_EYZ : R,
  E_X = E_EXZ ->
  E_Y = E_EYZ ->
  E_XY = E_CovXYZ + E_EXYZ_EYZZ ->
  cov E_XY E_X E_Y = E_CovXYZ + cov E_EXYZ_EYZZ E_EXZ E_EYZ.
Proof.
  intros. unfold cov. rewrite X, X0, X1. ring_paths.
Qed.
