(** Common definitions for covariance, variance, and correlation.

    Source: StatProofBook, definitions shared by the covariance proofs
    in this directory; no single page.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** Covariance via partition: Cov(X,Y) = E[XY] - E[X]*E[Y]. *)
Definition cov (E_XY E_X E_Y : R) : R :=
  E_XY - E_X * E_Y.

(** Variance: Var(X) = E[X^2] - (E[X])^2. *)
Definition variance (E_X2 E_X : R) : R :=
  E_X2 - E_X * E_X.

(** The centred form of the variance, after expanding (X - mu)^2 and
    applying linearity with mu = E[X]: E[X^2] - 2*E[X]*E[X] + E[X]*E[X]. *)
Definition var_centered (E_X2 E_X : R) : R :=
  E_X2 - 2 * E_X * E_X + E_X * E_X.

(** Correlation coefficient: rho(X,Y) = Cov(X,Y) / (sigma_X * sigma_Y). *)
Definition correlation (Cov_XY sigma_X sigma_Y : R) : R :=
  Cov_XY / (sigma_X * sigma_Y).

End Classical.
