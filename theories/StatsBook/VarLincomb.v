(** Variance of the linear combination of two random variables.
    StatProofBook P129 (var-lincomb), whose theorem is
    Var(aX + bY) = a^2*Var(X) + b^2*Var(Y) + 2ab*Cov(X,Y) for random
    variables X, Y. This file models no variable: the moments are real
    numbers, and the expansions of E[aX+bY] and E[(aX+bY)^2] by
    linearity of E are written into the statement.

    Source: StatProofBook P129 (var-lincomb), "Variance of the linear
    combination of two random variables", Joram Soch, 2020-07-07,
    https://statproofbook.github.io/P/var-lincomb.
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

Theorem var_lincomb : forall E_X2 E_X E_Y2 E_Y E_XY a b : R,
  variance (a * a * E_X2 + 2 * a * b * E_XY + b * b * E_Y2) (a * E_X + b * E_Y) =
  a * a * variance E_X2 E_X + b * b * variance E_Y2 E_Y + 2 * a * b * cov E_XY E_X E_Y.
Proof.
  intros. unfold variance, cov. cring_paths.
Qed.

End Classical.
