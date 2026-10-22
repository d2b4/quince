(** Relation of mutual information to marginal and joint entropy.
    StatProofBook P20 (dmi-mje).
    I(X,Y) = H(X) + H(Y) - H(X,Y).

    Source: StatProofBook P20 (dmi-mje), "Relation of mutual information
    to marginal and joint entropy", Joram Soch, 2020-01-13,
    https://statproofbook.github.io/P/dmi-mje.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring,
        Order; StatsBook CmiMjde; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import CmiMjde.
Local Open Scope hierarchy_scope.

(** The algebra is that of [CmiMjde], the continuous case. *)
Theorem dmi_mje : forall MI H_X H_Y H_XgY H_XY : R,
  MI = H_X - H_XgY ->
  H_XY = H_Y + H_XgY ->
  MI = H_X + H_Y - H_XY.
Proof. exact cmi_mjde. Qed.
