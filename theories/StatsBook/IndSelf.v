(** Self-independence of random event.
    StatProofBook P470 (ind-self), whose theorem is that an event E is
    independent of itself iff P(E) = 0 or P(E) = 1. This file models no
    event: P(E) is a real number in [0, 1], self-independence is
    P(E) * P(E) = P(E), and only the forward direction is proved.

    Source: StatProofBook P470 (ind-self), "Self-independence of random
    event", Joram Soch, 2024-09-20,
    https://statproofbook.github.io/P/ind-self.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    one direction of the stated theorem, for a real number);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem ind_self : forall P_E : R,
  (0 ≤ P_E) * (P_E ≤ 1) ->
  P_E * P_E = P_E ->
  (P_E = 0) + (P_E = 1).
Proof.
  intros P_E Hrange Hself.
  destruct (R_decidable_paths P_E 0) as [Hz | Hnz].
  - left. exact Hz.
  - right.
    assert (Hinv : (/ P_E) * P_E = 1) by (apply Rinv_l_left; exact Hnz).
    refine ((Rmult_1_l P_E)^ @ _).
    refine (ap (fun w => w * P_E) Hinv^ @ _).
    refine ((Rmult_assoc (/ P_E) P_E P_E)^ @ _).
    refine (ap (mult (/ P_E)) Hself @ _).
    exact Hinv.
Qed.

End Classical.
