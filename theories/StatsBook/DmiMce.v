(** Relation of mutual information to marginal and conditional entropy.
    StatProofBook P19 (dmi-mce).
    I(X,Y) = H(X) - H(X|Y) = H(Y) - H(Y|X).

    Source: StatProofBook P19 (dmi-mce), "Relation of mutual information
    to marginal and conditional entropy", Joram Soch, 2020-01-13,
    https://statproofbook.github.io/P/dmi-mce.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring,
        Order; StatsBook CmiMcde; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import CmiMcde.
Local Open Scope hierarchy_scope.

(** The algebra is that of [CmiMcde], the continuous case. *)
Theorem dmi_mce : forall MI H_X H_Y H_XgY H_YgX H_XY : R,
  MI = H_X + H_Y - H_XY ->
  H_XY = H_Y + H_XgY ->
  H_XY = H_X + H_YgX ->
  (MI = H_X - H_XgY) * (MI = H_Y - H_YgX).
Proof. exact cmi_mcde. Qed.
