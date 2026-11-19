(** The regression line goes through the center of mass point.
    StatProofBook P275 (slr-comp), whose theorem is that the ordinary
    least squares line of a simple linear regression passes through
    (x_bar, y_bar). This file proves P275's computation
    y_bar = beta0_hat + beta1_hat * x_bar for real numbers, with the OLS
    intercept beta0_hat = y_bar - beta1_hat * x_bar (StatProofBook
    P/slr-ols) a hypothesis; no data or regression is modelled.

    Source: StatProofBook P275 (slr-comp), "The regression line goes
    through the center of mass point", Joram Soch, 2021-10-27,
    https://statproofbook.github.io/P/slr-comp.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem's algebra); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem slr_comp : forall y_bar x_bar beta0_hat beta1_hat : R,
  beta0_hat = y_bar - beta1_hat * x_bar ->
  y_bar = beta0_hat + beta1_hat * x_bar.
Proof.
  intros y_bar x_bar beta0_hat beta1_hat H.
  rewrite H. cring_paths.
Qed.

End Classical.
