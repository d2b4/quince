(** Bonferroni's inequality.
    StatProofBook P484 (bonf-ineq).
    P(A ∩ B) >= P(A) + P(B) - 1, for the probabilities as real numbers,
    with the addition law P(A ∪ B) = P(A) + P(B) - P(A ∩ B) and
    P(A ∪ B) <= 1, the two facts the page's proof cites, as hypotheses.

    Source: StatProofBook P484 (bonf-ineq), "Bonferroni's inequality",
    Joram Soch, 2025-01-10, https://statproofbook.github.io/P/bonf-ineq.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem bonf_ineq : forall P_A P_B P_AB P_AuB : R,
  P_AuB = P_A + P_B - P_AB ->
  P_AuB ≤ 1 ->
  P_A + P_B - 1 ≤ P_AB.
Proof.
  intros P_A P_B P_AB P_AuB H1 H2.
  rewrite H1 in H2.
  (* H2 : P_A + P_B - P_AB ≤ 1 *)
  assert (H3 : (P_A + P_B - P_AB) + (P_AB - 1) ≤ 1 + (P_AB - 1)).
  { apply (Rplus_le_compat_r (P_A + P_B - P_AB) 1 (P_AB - 1) H2). }
  assert (Hl : (P_A + P_B - P_AB) + (P_AB - 1) = P_A + P_B - 1) by cring_paths.
  assert (Hr : 1 + (P_AB - 1) = P_AB) by cring_paths.
  exact (transport (fun y => P_A + P_B - 1 ≤ y) Hr
           (transport (fun x => x ≤ 1 + (P_AB - 1)) Hl H3)).
Qed.

End Classical.
