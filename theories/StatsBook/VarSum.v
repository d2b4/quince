(** Variance of the sum of two random variables.
    StatProofBook P128 (var-sum), whose theorem is
    Var(X+Y) = Var(X) + Var(Y) + 2*Cov(X,Y) for random variables X, Y.
    This file models no variable: the moments are real numbers, and
    E[X+Y] = E[X]+E[Y] and E[(X+Y)^2] = E[X^2]+2E[XY]+E[Y^2], by
    linearity of E, are written into the statement.

    Source: StatProofBook P128 (var-sum), "Variance of the sum of two
    random variables", Joram Soch, 2020-07-07,
    https://statproofbook.github.io/P/var-sum.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem in terms of moments); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem var_sum : forall E_X2 E_X E_Y2 E_Y E_XY : R,
  variance (E_X2 + 2 * E_XY + E_Y2) (E_X + E_Y) =
  variance E_X2 E_X + variance E_Y2 E_Y + 2 * cov E_XY E_X E_Y.
Proof.
  intros ? ? ? ? ?. unfold variance, cov. cring_paths.
Qed.

End Classical.
