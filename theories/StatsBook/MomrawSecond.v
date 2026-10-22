(** The second raw moment equals squared mean plus squared standard
    deviation.
    StatProofBook P172 (momraw-2nd).
    mu'_2 = E[X^2] = Var(X) + (E[X])^2.
    Rearranges Var(X) = E[X^2] - (E[X])^2.

    Source: StatProofBook P172 (momraw-2nd), "The second raw moment
    equals squared mean plus squared standard deviation", Joram Soch,
    2020-10-08, https://statproofbook.github.io/P/momraw-2nd.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Ring,
        Order; StatsBook StatsLibCov; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

Theorem momraw_2nd : forall E_X2 E_X : R,
  E_X2 = variance E_X2 E_X + E_X * E_X.
Proof.
  intros. unfold variance. ring_paths.
Qed.
