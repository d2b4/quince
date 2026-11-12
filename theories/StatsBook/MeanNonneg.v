(** Non-negativity of the expected value.
    StatProofBook P52 (mean-nonneg), whose theorem is E(X) >= 0 for a
    random variable X >= 0. This file models no variable and proves
    nothing of P52: its statement is its own hypothesis, 0 <= E_X for a
    real number E_X. For random variables the theorem is
    Probability/Expectation's [expect_nonneg] on a finite space and
    Probability/LebesgueExpectation's [expectation_nonneg].

    Source: StatProofBook P52 (mean-nonneg), "Non-negativity of the
    expected value", Joram Soch, 2020-02-13,
    https://statproofbook.github.io/P/mean-nonneg.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    no part of the stated theorem, whose inequality it takes as
    a hypothesis); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.

Theorem mean_nonneg : forall E_X : R,
  0 ≤ E_X ->
  0 ≤ E_X.
Proof.
  intros ? H. exact H.
Qed.
