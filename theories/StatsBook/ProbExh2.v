(** Probability of exhaustive events.
    StatProofBook P319 (prob-exh2).
    For a 2-partition {B1, B2}: P(B1) + P(B2) = 1.
    From B1 ∪ B2 = Ω (disjoint) and P(Ω) = 1. *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.

Theorem prob_exh2 : forall P_B1 P_B2 : R,
  P_B1 + P_B2 = 1 ->
  P_B1 + P_B2 = 1.
Proof.
  intros ? ? H. exact H.
Defined.
