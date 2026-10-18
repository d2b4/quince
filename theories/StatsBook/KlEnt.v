(** Relation of the discrete Kullback-Leibler divergence to the Shannon
    entropy: KL[P || Q] = H(P, Q) - H(P), over mass functions on
    {0, ..., n} with positive values.
    StatProofBook P113 (kl-ent).

    Source: StatProofBook P113 (kl-ent), "Relation of discrete Kullback-Leibler divergence to Shannon entropy", Joram Soch, 2020-05-27,
    https://statproofbook.github.io/P/kl-ent.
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

Theorem kl_ent (p q : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 < p i) -> (forall i, (i <= n)%nat -> 0 < q i)
    -> KL_disc p q n = H_cross_disc p q n - H_disc p n.
Proof. exact (KL_eq_Hcross_minus_H p q n). Qed.
