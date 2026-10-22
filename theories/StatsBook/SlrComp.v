(** The regression line goes through the center of mass point.
    StatProofBook P275 (slr-comp).
    y_bar = beta0_hat + beta1_hat * x_bar.

    Source: StatProofBook P275 (slr-comp), "The regression line goes
    through the center of mass point", Joram Soch, 2021-10-27,
    https://statproofbook.github.io/P/slr-comp.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring,
        Order; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.

Theorem slr_comp : forall y_bar x_bar beta0_hat beta1_hat : R,
  beta0_hat = y_bar - beta1_hat * x_bar ->
  y_bar = beta0_hat + beta1_hat * x_bar.
Proof.
  intros y_bar x_bar beta0_hat beta1_hat H.
  rewrite H. ring_paths.
Qed.
