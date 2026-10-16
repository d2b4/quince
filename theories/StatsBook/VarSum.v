(** Variance of the sum of two random variables.
    StatProofBook P128 (var-sum).
    Var(X+Y) = Var(X) + Var(Y) + 2*Cov(X,Y).
    Using E[X+Y] = E[X]+E[Y] and E[(X+Y)^2] = E[X^2]+2E[XY]+E[Y^2].

    Source: StatProofBook P128 (var-sum), "Variance of the sum of two
    random variables", Joram Soch, 2020-07-07,
    https://statproofbook.github.io/P/var-sum.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibCov.

Theorem var_sum : forall E_X2 E_X E_Y2 E_Y E_XY : R,
  variance (E_X2 + 2 * E_XY + E_Y2) (E_X + E_Y) =
  variance E_X2 E_X + variance E_Y2 E_Y + 2 * cov E_XY E_X E_Y.
Proof.
  intros ? ? ? ? ?. unfold variance, cov. ring_paths.
Defined.
