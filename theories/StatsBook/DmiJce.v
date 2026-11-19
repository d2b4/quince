(** Relation of mutual information to joint and conditional entropy.
    I(X,Y) = H(X,Y) - H(X|Y) - H(Y|X).
    StatProofBook P21 (dmi-jce), whose theorem is this identity for
    discrete random variables with a joint mass function. This file
    models no variable: the six quantities are real numbers, and what
    is proved is the algebra of the last step of P21's proof, from
    P20's relation I(X,Y) = H(X) + H(Y) - H(X,Y) and the chain rules
    H(X,Y) = H(X) + H(Y|X) = H(Y) + H(X|Y) taken as hypotheses (P21
    uses P19's two relations in place of the chain rules).

    Source: StatProofBook P21 (dmi-jce), "Relation of mutual information
    to joint and conditional entropy", Joram Soch, 2020-01-13,
    https://statproofbook.github.io/P/dmi-jce.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the algebra of the last step of the stated theorem's proof);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import CmiJcde.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** The algebra is that of [CmiJcde], the continuous case. *)
Theorem dmi_jce : forall MI H_X H_Y H_XgY H_YgX H_XY : R,
  MI = H_X + H_Y - H_XY ->
  H_XY = H_X + H_YgX ->
  H_XY = H_Y + H_XgY ->
  MI = H_XY - H_XgY - H_YgX.
Proof. exact cmi_jcde. Qed.

End Classical.
