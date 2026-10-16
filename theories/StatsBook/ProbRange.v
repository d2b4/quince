(** Range of probability.
    StatProofBook P246 (prob-range).
    0 <= P(E) <= 1. *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.

Theorem prob_range : forall P_E P_Ec : R,
  0 ≤ P_E ->
  P_E + P_Ec = 1 ->
  0 ≤ P_Ec ->
  (0 ≤ P_E) * (P_E ≤ 1).
Proof.
  intros P_E P_Ec H_nonneg H_sum H_nonneg_c.
  split.
  - exact H_nonneg.
  - (* P_E ≤ P_E + P_Ec = 1 *)
    destruct (Rle_plus_nonneg P_E P_Ec H_nonneg_c) as [Hlt | Heq].
    + left. destruct H_sum. exact Hlt.
    + right. exact (Heq @ H_sum).
Defined.
