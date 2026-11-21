(** Relation of mutual information to marginal and joint entropy.
    I(X,Y) = H(X) + H(Y) - H(X,Y).
    StatProofBook P20 (dmi-mje), whose theorem is this identity for
    discrete random variables with a joint mass function, proved from
    the definitions as sums over it. This file models no variable: the
    five quantities are real numbers, and the identity is derived by
    algebra from P19's first relation I(X,Y) = H(X) - H(X|Y) and the
    chain rule H(X,Y) = H(Y) + H(X|Y), taken as hypotheses.

    Source: StatProofBook P20 (dmi-mje), "Relation of mutual information
    to marginal and joint entropy", Joram Soch, 2020-01-13,
    https://statproofbook.github.io/P/dmi-mje.
    Layer: StatsBook.
    Provenance: StatProofBook; module P20 (dmi-mje); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 16 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem's identity from other relations taken as hypotheses);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import CmiMjde.
Local Open Scope hierarchy_scope.

(** The algebra is that of [CmiMjde], the continuous case. *)
Theorem dmi_mje `{ua : Univalence} : forall MI H_X H_Y H_XgY H_XY : R,
  MI = H_X - H_XgY ->
  H_XY = H_Y + H_XgY ->
  MI = H_X + H_Y - H_XY.
Proof. exact cmi_mjde. Qed.
