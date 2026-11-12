(** Linearity of the expected value.
    StatProofBook P53 (mean-lin), whose theorem is E(X + Y) = E(X) + E(Y)
    and E(aX) = a E(X) for random variables X, Y and a constant a. This
    file models no variable and proves nothing of P53: each statement
    is its own hypothesis, the expectations real numbers. For random
    variables the theorem is Probability/Expectation's [expect_plus]
    and [expect_scal] on a finite space, and
    Probability/LebesgueExpectation's [expectation_plus] and
    [expectation_scal].

    Source: StatProofBook P53 (mean-lin), "Linearity of the expected
    value", Joram Soch, 2020-02-13,
    https://statproofbook.github.io/P/mean-lin.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    no part of the stated theorem, whose equations it takes as
    hypotheses); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring.
Local Open Scope hierarchy_scope.

(** Additivity: E[X+Y] = E[X] + E[Y]. *)
Theorem mean_add : forall E_XplusY E_X E_Y : R,
  E_XplusY = E_X + E_Y ->
  E_XplusY = E_X + E_Y.
Proof.
  intros ? ? ? H. exact H.
Qed.

(** Scaling: E[aX] = a * E[X]. *)
Theorem mean_scal : forall E_aX a E_X : R,
  E_aX = a * E_X ->
  E_aX = a * E_X.
Proof.
  intros ? ? ? H. exact H.
Qed.
