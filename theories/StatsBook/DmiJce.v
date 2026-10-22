(** Relation of mutual information to joint and conditional entropy.
    StatProofBook P21 (dmi-jce).
    I(X,Y) = H(X,Y) - H(X|Y) - H(Y|X).

    Source: StatProofBook P21 (dmi-jce), "Relation of mutual information
    to joint and conditional entropy", Joram Soch, 2020-01-13,
    https://statproofbook.github.io/P/dmi-jce.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring,
        Order; StatsBook CmiJcde; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import CmiJcde.
Local Open Scope hierarchy_scope.

(** The algebra is that of [CmiJcde], the continuous case. *)
Theorem dmi_jce : forall MI H_X H_Y H_XgY H_YgX H_XY : R,
  MI = H_X + H_Y - H_XY ->
  H_XY = H_X + H_YgX ->
  H_XY = H_Y + H_XgY ->
  MI = H_XY - H_XgY - H_YgX.
Proof. exact cmi_jcde. Qed.
