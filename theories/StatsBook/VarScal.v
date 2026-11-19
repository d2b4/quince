(** Scaling of the variance upon multiplication with a constant.
    StatProofBook P127 (var-scal), whose theorem is
    Var(aX) = a^2 * Var(X) for a random variable X. This file models no
    variable: the moments are real numbers, and E[aX] = a E[X] and
    E[(aX)^2] = a^2 E[X^2], by linearity of E, are written into the
    statement.

    Source: StatProofBook P127 (var-scal), "Scaling of the variance upon
    multiplication with a constant", Joram Soch, 2020-07-07,
    https://statproofbook.github.io/P/var-scal.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem in terms of moments); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem var_scal : forall E_X2 E_X a : R,
  variance (a * a * E_X2) (a * E_X) = a * a * variance E_X2 E_X.
Proof.
  intros. unfold variance. cring_paths.
Qed.

End Classical.
