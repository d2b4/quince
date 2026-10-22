(** First raw moment is mean.
    StatProofBook P171 (momraw-1st).
    mu'_1 = E[(X-0)^1] = E[X] = mu.
    The first raw moment is the expected value by definition.

    Source: StatProofBook P171 (momraw-1st), "The first raw moment
    equals the mean", Joram Soch, 2020-10-08,
    https://statproofbook.github.io/P/momraw-1st.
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

(** The first raw moment E[(X-0)^1] simplifies to E[X].
    Model: momraw1 E_X := E_X - 0, the trivial centering at 0. *)
Definition momraw1 (E_X : R) : R := E_X - 0.

Theorem momraw_1st : forall E_X : R,
  momraw1 E_X = E_X.
Proof.
  intros ?. unfold momraw1. ring_paths.
Qed.
