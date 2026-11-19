(** Relation of mutual information to marginal and conditional entropy.
    I(X,Y) = H(X) - H(X|Y) = H(Y) - H(Y|X).
    StatProofBook P19 (dmi-mce), whose theorem is this identity for
    discrete random variables with a joint mass function, proved from
    the definitions as sums over it. This file models no variable: the
    six quantities are real numbers, and the identity is derived by
    algebra from P20's relation I(X,Y) = H(X) + H(Y) - H(X,Y) and the
    chain rules H(X,Y) = H(Y) + H(X|Y) = H(X) + H(Y|X), taken as
    hypotheses.

    Source: StatProofBook P19 (dmi-mce), "Relation of mutual information
    to marginal and conditional entropy", Joram Soch, 2020-01-13,
    https://statproofbook.github.io/P/dmi-mce.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem's identity from other relations taken as hypotheses);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import CmiMcde.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** The algebra is that of [CmiMcde], the continuous case. *)
Theorem dmi_mce : forall MI H_X H_Y H_XgY H_YgX H_XY : R,
  MI = H_X + H_Y - H_XY ->
  H_XY = H_Y + H_XgY ->
  H_XY = H_X + H_YgX ->
  (MI = H_X - H_XgY) * (MI = H_Y - H_YgX).
Proof. exact cmi_mcde. Qed.

End Classical.
