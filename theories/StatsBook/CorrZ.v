(** Correlation coefficient in terms of standard scores.
    rho(X,Y) = E[z_X z_Y] with z_X = (X - mu_X) / sigma_X: expanding
    (X - mu_X)(Y - mu_Y) by linearity of E gives
    (E[XY] - E[X] E[Y]) / (sigma_X sigma_Y) = Cov(X,Y) / (sigma_X sigma_Y).
    StatProofBook P299 (corrsamp-z), whose theorem is the sample version
    r_xy = (1 / (n - 1)) sum_i z_i^(x) z_i^(y) for two samples of size n.
    This file proves the population analogue, with the moments as real
    numbers and E[z_X z_Y] given by its expansion ([E_zXzY]); the sample
    statement is StatsBook/CorrSampZ.

    Source: StatProofBook P299 (corrsamp-z), "Sample correlation in terms of standard scores", Joram Soch, 2021-12-14,
    https://statproofbook.github.io/P/corrsamp-z.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the population analogue of the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** E[z_X z_Y] after expanding (X - mu_X)(Y - mu_Y) by linearity of E,
    with mu_X = E[X] and mu_Y = E[Y]. *)
Definition E_zXzY (E_XY E_X E_Y sigma_X sigma_Y : R) : R :=
  (E_XY - E_Y * E_X - E_X * E_Y + E_X * E_Y) / (sigma_X * sigma_Y).

Example E_zXzY_unfold (a b c d e : R)
  : E_zXzY a b c d e = (a - c * b - b * c + b * c) / (d * e) := idpath.

Theorem corr_z : forall E_XY E_X E_Y sigma_X sigma_Y : R,
  0 < sigma_X -> 0 < sigma_Y ->
  E_zXzY E_XY E_X E_Y sigma_X sigma_Y =
    correlation (cov E_XY E_X E_Y) sigma_X sigma_Y.
Proof.
  intros. unfold E_zXzY, correlation, cov. cfield_lra.
Qed.

End Classical.
