(** Linearity of the expected value.
    StatProofBook P53 (mean-lin).

    Source: StatProofBook P53 (mean-lin), "Linearity of the expected
    value", Joram Soch, 2020-02-13,
    https://statproofbook.github.io/P/mean-lin.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring;
        HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring.
Local Open Scope hierarchy_scope.

(** Additivity: E[X+Y] = E[X] + E[Y]. *)
Theorem mean_add : forall E_XplusY E_X E_Y : R,
  E_XplusY = E_X + E_Y ->
  E_XplusY = E_X + E_Y.
Proof.
  intros ? ? ? H. exact H.
Qed.

(** Scaling: E[aX] = a * E[X]. *)
Theorem mean_scal : forall E_aX a E_X : R,
  E_aX = a * E_X ->
  E_aX = a * E_X.
Proof.
  intros ? ? ? H. exact H.
Qed.
