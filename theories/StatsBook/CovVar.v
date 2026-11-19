(** Self-covariance equals variance.
    StatProofBook P352 (cov-var).
    Cov(X,X) = Var(X), with the moments as real numbers, Cov and Var in
    their partition forms E[XY] - E[X]E[Y] and E[X^2] - E[X]^2, and
    E[X X] given as E[X^2]; not the page's centred definitions.

    Source: StatProofBook P352 (cov-var), "Self-covariance equals
    variance", Joram Soch, 2022-09-26,
    https://statproofbook.github.io/P/cov-var.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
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

(** Cov(X,X) = Var(X), since E[X*X] = E[X^2]. *)
Theorem cov_var : forall E_X2 E_X : R,
  cov E_X2 E_X E_X = variance E_X2 E_X.
Proof.
  intros ? ?. unfold cov, variance. cring_paths.
Qed.

End Classical.
