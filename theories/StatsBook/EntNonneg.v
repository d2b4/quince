(** Non-negativity of the Shannon entropy: H(P) >= 0 for a mass function
    with 0 < p(i) <= 1 on {0, ..., n}, the instance of StatsBook/EntZero's
    [ent_nonneg0], which allows zero masses.
    StatProofBook P57 (ent-nonneg).

    Source: StatProofBook P57 (ent-nonneg), "Non-negativity of the Shannon entropy", Joram Soch, 2020-02-19,
    https://statproofbook.github.io/P/ent-nonneg.
    Layer: StatsBook.
    Provenance: StatProofBook; module P57 (ent-nonneg); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 14 upstream lines; mechanical.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived.
From Quince.StatsBook Require Import StatsLibEntropy EntZero.
Local Open Scope hierarchy_scope.

Theorem ent_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 < f i) -> (forall i, (i <= n)%nat -> f i ≤ 1)
    -> 0 ≤ H_disc f n.
Proof. intros Hpos. exact (ent_nonneg0 f n (fun i Hi => Rlt_le_incl _ _ (Hpos i Hi))). Qed.
