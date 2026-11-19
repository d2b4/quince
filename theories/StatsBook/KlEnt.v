(** Relation of the discrete Kullback-Leibler divergence to the Shannon
    entropy: KL[P || Q] = H(P, Q) - H(P), over mass functions on
    {0, ..., n} with positive values, the instance of StatsBook/EntZero's
    [kl_ent0], which allows zero masses.
    StatProofBook P113 (kl-ent).

    Source: StatProofBook P113 (kl-ent), "Relation of discrete Kullback-Leibler divergence to Shannon entropy", Joram Soch, 2020-05-27,
    https://statproofbook.github.io/P/kl-ent.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived.
From Quince.StatsBook Require Import StatsLibEntropy EntZero.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem kl_ent (p q : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 < p i) -> (forall i, (i <= n)%nat -> 0 < q i)
    -> KL_disc p q n = H_cross_disc p q n - H_disc p n.
Proof.
  intros Hp Hq.
  exact (kl_ent0 p q n (fun i Hi => Rlt_le_incl _ _ (Hp i Hi)) (fun i Hi _ => Hq i Hi)).
Qed.

End Classical.
