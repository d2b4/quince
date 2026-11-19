(** Partition of variance into expected values.
    StatProofBook P104 (var-mean), whose theorem is
    Var(X) = E[X^2] - E[X]^2 for a random variable X. This file models
    no variable: the moments are real numbers, and E[(X - mu)^2]
    expanded by linearity of E is the definition [var_centered]; what is
    proved is the final rearrangement.

    Source: StatProofBook P104 (var-mean), "Partition of variance into
    expected values", Joram Soch, 2020-05-19,
    https://statproofbook.github.io/P/var-mean.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem in terms of moments); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms.
From Quince.StatsBook Require Import StatsLibCov MomcentSecond.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** Var(X) = E[X^2] - E[X]^2 ([StatsLibCov]'s [variance]) is the
    expansion of E[(X - mu)^2] ([var_centered]); the statement is
    [MomcentSecond]'s. *)
Theorem var_mean : forall E_X2 E_X : R,
  var_centered E_X2 E_X = variance E_X2 E_X.
Proof. exact momcent_2nd. Qed.

End Classical.
