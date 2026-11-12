(** Law of total expectation.
    StatProofBook P291 (mean-tot), whose theorem is E[X] = E[E[X|Y]]
    for random variables X and Y. This file models no variable and
    proves nothing of P291: for Y with two values it states
    E[X] = E[X|Y=1]*P(Y=1) + E[X|Y=2]*P(Y=2) as its own hypothesis,
    the expectations and probabilities real numbers.

    Source: StatProofBook P291 (mean-tot), "Law of total expectation",
    Joram Soch, 2021-11-26, https://statproofbook.github.io/P/mean-tot.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    no part of the stated theorem, whose two-cell equation it
    takes as a hypothesis); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.

Theorem mean_tot : forall E_X E_XgY1 E_XgY2 P_Y1 P_Y2 : R,
  P_Y1 + P_Y2 = 1 ->
  E_X = E_XgY1 * P_Y1 + E_XgY2 * P_Y2 ->
  E_X = E_XgY1 * P_Y1 + E_XgY2 * P_Y2.
Proof.
  intros E_X E_XgY1 E_XgY2 P_Y1 P_Y2 H H0.
  exact H0.
Qed.
