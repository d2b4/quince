(** Probability under mutual exclusivity.
    StatProofBook P242 (prob-exc).
    If A and B are mutually exclusive (P(A,B) = 0), then
    P(A or B) = P(A) + P(B). *)

From HoTT Require Import Basics Types.
From HoTT.Classes Require Import interfaces.canonical_names.
From Quince.Reals Require Import Axioms Ring Order.

Theorem prob_exc : forall P_A P_B P_AorB P_AB : R,
  P_AorB = P_A + P_B - P_AB ->
  P_AB = 0 ->
  P_AorB = P_A + P_B.
Proof.
  intros P_A P_B P_AorB P_AB H1 H2.
  (* H1: P_AorB = P_A + P_B - P_AB, H2: P_AB = 0 *)
  (* Goal: P_AorB = P_A + P_B *)
  (* P_AorB = P_A + P_B - P_AB [H1]
            = P_A + P_B - 0 [H2]
            = P_A + P_B [ring] *)
  transitivity (P_A + P_B - P_AB).
  - exact H1.
  - transitivity (P_A + P_B - 0).
    + exact (ap (fun w => P_A + P_B - w) H2).
    + ring_paths.
Defined.
