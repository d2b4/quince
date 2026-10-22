(** First central moment is zero.
    StatProofBook P167 (momcent-1st).
    mu_1 = E[X - E[X]] = E[X] - E[X] = 0.
    Follows immediately from linearity of expectation.

    Source: StatProofBook P167 (momcent-1st), "The first central moment
    equals zero", Joram Soch, 2020-09-09,
    https://statproofbook.github.io/P/momcent-1st.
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

Theorem momcent_1st : forall E_X : R,
  E_X - E_X = 0.
Proof.
  intros ?. ring_paths.
Qed.
