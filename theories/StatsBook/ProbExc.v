(** Probability under mutual exclusivity.
    StatProofBook P242 (prob-exc), whose theorem is that for mutually
    exclusive statements A and B about random variables,
    p(A or B) = p(A) + p(B). This file proves the last step of P242's
    proof for probabilities as real numbers: from the addition law
    P(A or B) = P(A) + P(B) - P(A,B), a hypothesis here, and
    P(A,B) = 0, it concludes P(A or B) = P(A) + P(B).

    Source: StatProofBook P242 (prob-exc), "Probability under mutual
    exclusivity", Joram Soch, 2021-07-23,
    https://statproofbook.github.io/P/prob-exc.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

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
    + cring_paths.
Qed.

End Classical.
