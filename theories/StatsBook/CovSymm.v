(** Symmetry of the covariance.
    StatProofBook P353 (cov-symm).
    Cov(X,Y) = Cov(Y,X).

    Source: StatProofBook P353 (cov-symm), "Symmetry of the covariance",
    Joram Soch, 2022-09-26, https://statproofbook.github.io/P/cov-symm.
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

(** Cov(X,Y) = Cov(Y,X) since E[XY] = E[YX] and multiplication commutes. *)
Theorem cov_symm : forall E_XY E_X E_Y : R,
  cov E_XY E_X E_Y = cov E_XY E_Y E_X.
Proof.
  intros ? ? ?. unfold cov. ring_paths.
Qed.
