(** Additivity of the variance for independent random variables.
    StatProofBook P130 (var-add), whose theorem is
    Var(X+Y) = Var(X) + Var(Y) for independent random variables X, Y.
    This file models no variable: the moments are real numbers, Var is
    [variance], E[X^2] - E[X]^2, the expansions of E[X+Y] and E[(X+Y)^2]
    by linearity of E are written into the statement, and independence
    is the hypothesis E[XY] = E[X]*E[Y] (Cov(X,Y) = 0, StatProofBook
    P/cov-ind) in place of p(X,Y) = p(X) p(Y).

    Source: StatProofBook P130 (var-add), "Additivity of the variance
    for independent random variables", Joram Soch, 2020-07-07,
    https://statproofbook.github.io/P/var-add.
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

Theorem var_add : forall E_X2 E_X E_Y2 E_Y E_XY : R,
  E_XY = E_X * E_Y ->
  variance (E_X2 + 2 * E_XY + E_Y2) (E_X + E_Y) =
  variance E_X2 E_X + variance E_Y2 E_Y.
Proof.
  intros ? ? ? ? ? H. unfold variance. rewrite H. cring_paths.
Qed.

End Classical.
