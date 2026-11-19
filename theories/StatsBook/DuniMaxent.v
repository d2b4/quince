(** The discrete uniform distribution maximises entropy for finite
    support: H(P) <= ln (n + 1) for every mass function on {0, ..., n}
    with positive values, since H(P) = ln (n + 1) - KL[P || U]: the
    instance of StatsBook/EntZero's [duni_maxent0], which allows zero
    masses. StatProofBook P411 (duni-maxent).

    Source: StatProofBook P411 (duni-maxent), "Discrete uniform distribution maximizes entropy for finite support", Joram Soch, 2023-08-18,
    https://statproofbook.github.io/P/duni-maxent.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived Sum.
From Quince.Analysis Require Import Ln.
From Quince.StatsBook Require Import StatsLibEntropy EntZero.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem duni_maxent (f : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 < f i) -> sum_f_R0 f n = 1 -> H_disc f n ≤ ln (INR (S n)).
Proof.
  intros Hpos. exact (duni_maxent0 f n (fun i Hi => Rlt_le_incl _ _ (Hpos i Hi))).
Qed.

End Classical.
