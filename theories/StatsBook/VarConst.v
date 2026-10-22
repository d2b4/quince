(** Variance of constant is zero.
    StatProofBook P124 (var-const).
    Var(a) = 0 for any constant a.
    Since E[a] = a and E[a^2] = a^2, Var = a^2 - a^2 = 0.

    Source: StatProofBook P124 (var-const), "Variance of constant is
    zero", Joram Soch, 2020-06-27,
    https://statproofbook.github.io/P/var-const.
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

Theorem var_const : forall a : R,
  variance (a * a) a = 0.
Proof.
  intros ?. unfold variance. ring_paths.
Qed.
