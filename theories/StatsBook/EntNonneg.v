(** Non-negativity of the Shannon entropy: H(P) >= 0 for a mass function
    with 0 < p(i) <= 1 on {0, ..., n}.
    StatProofBook P57 (ent-nonneg).

    Source: StatProofBook P57 (ent-nonneg), "Non-negativity of the Shannon entropy", Joram Soch, 2020-02-19,
    https://statproofbook.github.io/P/ent-nonneg.
    Layer: StatsBook.
    Dependencies: Reals/Axioms, Order; StatsBook/StatsLibEntropy.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibEntropy.
Local Open Scope hierarchy_scope.

Theorem ent_nonneg (f : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 < f i) -> (forall i, (i <= n)%nat -> f i ≤ 1)
    -> 0 ≤ H_disc f n.
Proof. exact (H_disc_nonneg f n). Qed.
