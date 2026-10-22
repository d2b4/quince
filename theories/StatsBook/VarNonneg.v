(** Non-negativity of the variance.
    StatProofBook P123 (var-nonneg).
    Var(X) >= 0.

    Source: StatProofBook P123 (var-nonneg), "Non-negativity of the variance", Joram Soch, 2020-06-06, https://statproofbook.github.io/P/var-nonneg.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations, OrderedRing,
        OrderedSquares; Reals Axioms, Ring, Order; StatsBook
        StatsLibCov; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations OrderedRing OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

Theorem var_nonneg : forall E_X2 E_X : R,
  E_X * E_X ≤ E_X2 ->
  0 ≤ variance E_X2 E_X.
Proof.
  intros E_X2 E_X H.
  unfold variance.
  exact (sub_nonneg_of_le (E_X * E_X) E_X2 H).
Qed.
