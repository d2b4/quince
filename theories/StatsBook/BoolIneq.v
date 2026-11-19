(** Boole's inequality for two events.
    StatProofBook P483 (bool-ineq), whose theorem is
    p(union of the A_i) <= sum of the p(A_i) for a countable sequence of
    events. This file proves P(A ∪ B) <= P(A) + P(B), the inductive step
    of the page's proof, for real numbers, with the addition law
    P(A ∪ B) = P(A) + P(B) - P(A ∩ B) and P(A ∩ B) >= 0 as hypotheses.

    Source: StatProofBook P483 (bool-ineq), "Boole's inequality", Joram
    Soch, 2025-01-10, https://statproofbook.github.io/P/bool-ineq.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order Inequalities.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem bool_ineq : forall P_A P_B P_AB P_AuB : R,
  P_AuB = P_A + P_B - P_AB ->
  0 ≤ P_AB ->
  P_AuB ≤ P_A + P_B.
Proof.
  intros P_A P_B P_AB P_AuB H_eq H_AB.
  refine (transport (fun w => w ≤ P_A + P_B) H_eq^ _).
  apply (Rminus_le_self (P_A + P_B) P_AB H_AB).
Qed.

End Classical.
