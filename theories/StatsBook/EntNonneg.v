(** Non-negativity of the Shannon entropy: H(P) >= 0 for a mass function
    with 0 < p(i) <= 1 on {0, ..., n}, the instance of StatsBook/EntZero's
    [ent_nonneg0], which allows zero masses.
    StatProofBook P57 (ent-nonneg).

    Source: StatProofBook P57 (ent-nonneg), "Non-negativity of the Shannon entropy", Joram Soch, 2020-02-19,
    https://statproofbook.github.io/P/ent-nonneg.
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

Theorem ent_nonneg (f : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 < f i) -> (forall i, (i <= n)%nat -> f i ≤ 1)
    -> 0 ≤ H_disc f n.
Proof. intros Hpos. exact (ent_nonneg0 f n (fun i Hi => Rlt_le_incl _ _ (Hpos i Hi))). Qed.

End Classical.
