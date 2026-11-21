(** Relation of the discrete Kullback-Leibler divergence to the Shannon
    entropy: KL[P || Q] = H(P, Q) - H(P), over mass functions on
    {0, ..., n} with positive values, the instance of StatsBook/EntZero's
    [kl_ent0], which allows zero masses.
    StatProofBook P113 (kl-ent).

    Source: StatProofBook P113 (kl-ent), "Relation of discrete Kullback-Leibler divergence to Shannon entropy", Joram Soch, 2020-05-27,
    https://statproofbook.github.io/P/kl-ent.
    Layer: StatsBook.
    Provenance: StatProofBook; module P113 (kl-ent); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 24 upstream lines; reproved.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived.
From Quince.StatsBook Require Import StatsLibEntropy EntZero.
Local Open Scope hierarchy_scope.

Theorem kl_ent `{lem : ExcludedMiddle} `{ua : Univalence} (p q : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 < p i) -> (forall i, (i <= n)%nat -> 0 < q i)
    -> KL_disc p q n = H_cross_disc p q n - H_disc p n.
Proof.
  intros Hp Hq.
  exact (kl_ent0 p q n (fun i Hi => Rlt_le_incl _ _ (Hp i Hi)) (fun i Hi _ => Hq i Hi)).
Qed.
