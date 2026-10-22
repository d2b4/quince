(** Partition of covariance into expected values.
    StatProofBook P118 (cov-mean).
    Cov(X,Y) = E[XY] - E[X] * E[Y].
    Starting from the centered definition E[(X-mu_X)(Y-mu_Y)],
    expand the product and apply linearity of expectation.

    Source: StatProofBook P118 (cov-mean), "Partition of covariance into
    expected values", Joram Soch, 2020-06-02,
    https://statproofbook.github.io/P/cov-mean.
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

(** Centered definition of covariance after expanding (X-mu)(Y-nu)
    and applying linearity of E:
    E[(X-E[X])(Y-E[Y])] = E[XY] - E[Y]*E[X] - E[X]*E[Y] + E[X]*E[Y]. *)
Definition cov_centered (E_XY E_X E_Y : R) : R :=
  E_XY - E_Y * E_X - E_X * E_Y + E_X * E_Y.

Theorem cov_mean : forall E_XY E_X E_Y : R,
  cov_centered E_XY E_X E_Y = cov E_XY E_X E_Y.
Proof.
  intros ? ? ?. unfold cov_centered, cov. ring_paths.
Qed.
