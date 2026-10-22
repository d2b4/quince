(** Additivity of the variance for independent random variables.
    StatProofBook P130 (var-add).
    If X and Y are independent (E[XY] = E[X]*E[Y]),
    then Var(X+Y) = Var(X) + Var(Y).
    Follows from var-sum with Cov(X,Y) = 0 under independence.

    Source: StatProofBook P130 (var-add), "Additivity of the variance
    for independent random variables", Joram Soch, 2020-07-07,
    https://statproofbook.github.io/P/var-add.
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

Theorem var_add : forall E_X2 E_X E_Y2 E_Y E_XY : R,
  E_XY = E_X * E_Y ->
  variance (E_X2 + 2 * E_XY + E_Y2) (E_X + E_Y) =
  variance E_X2 E_X + variance E_Y2 E_Y.
Proof.
  intros ? ? ? ? ? H. unfold variance. rewrite H. ring_paths.
Qed.
