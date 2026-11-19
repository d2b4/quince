(** Law of total variance.
    StatProofBook P292 (var-tot), whose theorem is
    Var(Y) = E[Var(Y|X)] + Var[E(Y|X)] for random variables X, Y on one
    probability space, Var(Y) finite. This file proves the algebra of
    P292's proof with the moments as real numbers: the two uses of the
    law of total expectation, E[Y] = E[E[Y|X]] and
    E[Y^2] = E[Var(Y|X)] + E[E[Y|X]^2] (with linearity of E), are
    hypotheses; no conditional expectation is modelled.

    Source: StatProofBook P292 (var-tot), "Law of total variance",
    Joram Soch, 2021-11-26, https://statproofbook.github.io/P/var-tot.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem's algebra, in terms of moments); see the LICENSE file in this directory and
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

(** Model: E_VarYX = E[Var(Y|X)], E_EYX2 = E[E[Y|X]^2], E_EYX = E[E[Y|X]].
    Hypotheses, from the tower property: E[Y] = E_EYX and
    E[Y^2] = E_VarYX + E_EYX2. *)
Theorem var_tot : forall E_Y2 E_Y E_VarYX E_EYX2 E_EYX : R,
  E_Y = E_EYX ->
  E_Y2 = E_VarYX + E_EYX2 ->
  variance E_Y2 E_Y = E_VarYX + variance E_EYX2 E_EYX.
Proof.
  intros. unfold variance. rewrite X, X0. cring_paths.
Qed.

End Classical.
