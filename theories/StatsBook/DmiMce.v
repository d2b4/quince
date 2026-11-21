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
    Provenance: StatProofBook; module P19 (dmi-mce); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 17 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem's identity from other relations taken as hypotheses);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import CmiMcde.
Local Open Scope hierarchy_scope.

(** The algebra is that of [CmiMcde], the continuous case. *)
Theorem dmi_mce `{ua : Univalence} : forall MI H_X H_Y H_XgY H_YgX H_XY : R,
  MI = H_X + H_Y - H_XY ->
  H_XY = H_Y + H_XgY ->
  H_XY = H_X + H_YgX ->
  (MI = H_X - H_XgY) * (MI = H_Y - H_YgX).
Proof. exact cmi_mcde. Qed.
