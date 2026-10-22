(** Law of total variance.
    StatProofBook P292 (var-tot).
    Var(Y) = E[Var(Y|X)] + Var[E(Y|X)].
    Using E[Y^2] = E[Var(Y|X) + E[Y|X]^2] (iterated expectation)
    and E[Y] = E[E[Y|X]] (tower property).

    Source: StatProofBook P292 (var-tot), "Law of total variance",
    Joram Soch, 2021-11-26, https://statproofbook.github.io/P/var-tot.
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

(** Model: E_VarYX = E[Var(Y|X)], E_EYX2 = E[E[Y|X]^2], E_EYX = E[E[Y|X]].
    Tower property gives: E[Y] = E_EYX and E[Y^2] = E_VarYX + E_EYX2. *)
Theorem var_tot : forall E_Y2 E_Y E_VarYX E_EYX2 E_EYX : R,
  E_Y = E_EYX ->
  E_Y2 = E_VarYX + E_EYX2 ->
  variance E_Y2 E_Y = E_VarYX + variance E_EYX2 E_EYX.
Proof.
  intros. unfold variance. rewrite X, X0. ring_paths.
Qed.
