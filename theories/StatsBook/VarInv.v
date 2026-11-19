(** Invariance of the variance under addition of a constant.
    StatProofBook P126 (var-inv), whose theorem is Var(X + a) = Var(X)
    for a random variable X. This file models no variable: the moments
    are real numbers, and E[X+a] = E[X]+a and
    E[(X+a)^2] = E[X^2]+2a*E[X]+a^2, by linearity of E, are written into
    the statement.

    Source: StatProofBook P126 (var-inv), "Invariance of the variance
    under addition of a constant", Joram Soch, 2020-07-07,
    https://statproofbook.github.io/P/var-inv.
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

Theorem var_inv : forall E_X2 E_X a : R,
  variance (E_X2 + 2 * a * E_X + a * a) (E_X + a) = variance E_X2 E_X.
Proof.
  intros ? ? ?. unfold variance. cring_paths.
Qed.

End Classical.
