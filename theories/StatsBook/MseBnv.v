(** Partition of the mean squared error into bias and variance.
    MSE(theta_hat) = Var(theta_hat) + Bias(theta_hat, theta)^2.
    StatProofBook P5 (mse-bnv), for an estimator theta_hat. This file
    models no estimator: E[theta_hat^2] and E[theta_hat] are real
    numbers, the mean squared error is the definition [mse], the
    expansion E[theta_hat^2] - 2 theta E[theta_hat] + theta^2 after
    linearity (not proved here), the variance is [StatsLibCov]'s
    E[theta_hat^2] - E[theta_hat]^2, and what is proved is the algebra
    between them. P5's proof adds and subtracts E[theta_hat] inside
    the expectation instead.

    Source: StatProofBook P5 (mse-bnv), "Partition of the mean squared
    error into bias and variance", Joram Soch, 2019-11-27,
    https://statproofbook.github.io/P/mse-bnv.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem in terms of moments);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Definition bias (E_th theta : R) : R := E_th - theta.

(** MSE after expanding (theta_hat - theta)^2 and applying linearity:
    E[theta_hat^2] - 2*theta*E[theta_hat] + theta^2. *)
Definition mse (E_th2 E_th theta : R) : R :=
  E_th2 - 2 * theta * E_th + theta * theta.

Theorem mse_bnv : forall E_th2 E_th theta : R,
  mse E_th2 E_th theta = variance E_th2 E_th + bias E_th theta * bias E_th theta.
Proof.
  intros. unfold mse, variance, bias. cring_paths.
Qed.

End Classical.
