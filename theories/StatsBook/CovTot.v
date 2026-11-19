(** Law of total covariance.
    StatProofBook P293 (cov-tot).
    Cov(X,Y) = E[Cov(X,Y|Z)] + Cov(E[X|Z], E[Y|Z]).
    The last steps of the page's proof, for real moments: the law of
    total expectation E[X] = E[E[X|Z]], E[Y] = E[E[Y|Z]], and
    E[XY] = E[Cov(X,Y|Z)] + E[E[X|Z] E[Y|Z]] (total expectation with
    the conditional covariance partition), are hypotheses. Analogous to
    var-tot.

    Source: StatProofBook P293 (cov-tot), "Law of total covariance",
    Joram Soch, 2021-11-26, https://statproofbook.github.io/P/cov-tot.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof); see the LICENSE file in this directory and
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

(** Model:
    - E_CovXYZ = E[Cov(X,Y|Z)]
    - E_EXYZ_EYZZ = E[E[X|Z]*E[Y|Z]]
    - E_EXZ = E[E[X|Z]], E_EYZ = E[E[Y|Z]]
    Hypotheses, the tower property and for E[XY] also the conditional
    covariance partition: E[X] = E_EXZ, E[Y] = E_EYZ,
    E[XY] = E_CovXYZ + E_EXYZ_EYZZ *)
Theorem cov_tot : forall E_XY E_X E_Y E_CovXYZ E_EXYZ_EYZZ E_EXZ E_EYZ : R,
  E_X = E_EXZ ->
  E_Y = E_EYZ ->
  E_XY = E_CovXYZ + E_EXYZ_EYZZ ->
  cov E_XY E_X E_Y = E_CovXYZ + cov E_EXYZ_EYZZ E_EXZ E_EYZ.
Proof.
  intros. unfold cov. rewrite X, X0, X1. cring_paths.
Qed.

End Classical.
