(** Non-negativity of the Kullback-Leibler divergence (Gibbs'
    inequality), from ln x <= x - 1 and the normalisation of both mass
    functions.
    StatProofBook P117 (kl-nonneg).

    Source: StatProofBook P117 (kl-nonneg), "Non-negativity of the Kullback-Leibler divergence", Joram Soch, 2020-05-31,
    https://statproofbook.github.io/P/kl-nonneg.
    Layer: StatsBook.
    Dependencies: Reals/Axioms, Order, Sum; StatsBook/StatsLibEntropy.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order Sum.
From Quince.StatsBook Require Import StatsLibEntropy.
Local Open Scope hierarchy_scope.

Theorem kl_nonneg (p q : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 < p i) -> (forall i, (i <= n)%nat -> 0 < q i)
    -> sum_f_R0 p n = 1 -> sum_f_R0 q n = 1 -> 0 ≤ KL_disc p q n.
Proof. exact (KL_disc_nonneg p q n). Qed.
