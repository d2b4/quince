(** Relation of continuous mutual information to marginal and joint
    differential entropy.
    StatProofBook P59 (cmi-mjde).
    I(X,Y) = h(X) + h(Y) - h(X,Y).

    Source: StatProofBook P59 (cmi-mjde), "Relation of continuous mutual
    information to marginal and joint differential entropy", Joram Soch,
    2020-02-21, https://statproofbook.github.io/P/cmi-mjde.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring,
        Order; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.

Theorem cmi_mjde : forall MI h_X h_Y h_XgY h_XY : R,
  MI = h_X - h_XgY ->
  h_XY = h_Y + h_XgY ->
  MI = h_X + h_Y - h_XY.
Proof.
  intros MI h_X h_Y h_XgY h_XY H1 H2.
  rewrite H1, H2. lra_ring.
Qed.
