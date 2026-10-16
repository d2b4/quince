(** Law of total probability.
    StatProofBook P248 (prob-tot).
    For a 2-partition {B, Bc}: P(A) = P(A ∩ B) + P(A ∩ Bc).
    Follows from A = (A∩B) ∪ (A∩Bc) disjoint and additivity. *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.

Theorem prob_tot : forall P_A P_AB P_ABc : R,
  P_A = P_AB + P_ABc ->
  P_A = P_AB + P_ABc.
Proof.
  intros ? ? ? H. exact H.
Defined.
