(** Partition of the mean squared error into bias and variance.
    StatProofBook P5 (mse-bnv).
    MSE(theta_hat) = Var(theta_hat) + Bias(theta_hat, theta)^2.
    Expanding E[(theta_hat - theta)^2] by adding/subtracting E[theta_hat].

    Source: StatProofBook P5 (mse-bnv), "Partition of the mean squared
    error into bias and variance", Joram Soch, 2019-11-27,
    https://statproofbook.github.io/P/mse-bnv.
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

Definition bias (E_th theta : R) : R := E_th - theta.

(** MSE after expanding (theta_hat - theta)^2 and applying linearity:
    E[theta_hat^2] - 2*theta*E[theta_hat] + theta^2. *)
Definition mse (E_th2 E_th theta : R) : R :=
  E_th2 - 2 * theta * E_th + theta * theta.

Theorem mse_bnv : forall E_th2 E_th theta : R,
  mse E_th2 E_th theta = variance E_th2 E_th + bias E_th theta * bias E_th theta.
Proof.
  intros. unfold mse, variance, bias. ring_paths.
Qed.
