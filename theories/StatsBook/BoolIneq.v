(** Boole's inequality.
    StatProofBook P483 (bool-ineq).
    P(A ∪ B) <= P(A) + P(B).

    Source: StatProofBook P483 (bool-ineq), "Boole's inequality", Joram
    Soch, 2025-01-10, https://statproofbook.github.io/P/bool-ineq.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.

(** * Helper lemmas *)

Lemma Ropp_0_lt (x : R) : 0 < x -> -x < 0.
Proof.
  intro H.
  pose proof (Rplus_lt_compat_l (-x) 0 x H) as H'.
  refine (transport (fun w => -x < w) (Rplus_opp_l x) _).
  refine (transport (fun w => w < (-x + x)) (Rplus_0_r (-x)) H').
Defined.

Lemma Ropp_le_0 (x : R) : 0 ≤ x -> -x ≤ 0.
Proof.
  intros [H | E].
  - left. exact (Ropp_0_lt x H).
  - right.
    assert (Hneg : -x = -0) by (exact (ap (fun w => - w) E^)).
    assert (H0 : -0 = 0) by ring_paths.
    exact (Hneg @ H0).
Defined.

Lemma Rle_sub_nonneg (a y : R) : 0 ≤ y -> a - y ≤ a.
Proof.
  intro Hy.
  pose proof (Ropp_le_0 y Hy) as Hneg.
  pose proof (Rplus_le_compat_l a (-y) 0 Hneg) as H.
  exact (transport (fun w => (a - y) ≤ w) (Rplus_0_r a) H).
Defined.

Theorem bool_ineq : forall P_A P_B P_AB P_AuB : R,
  P_AuB = P_A + P_B - P_AB ->
  0 ≤ P_AB ->
  P_AuB ≤ P_A + P_B.
Proof.
  intros P_A P_B P_AB P_AuB H_eq H_AB.
  refine (transport (fun w => w ≤ P_A + P_B) H_eq^ _).
  apply (Rle_sub_nonneg (P_A + P_B) P_AB H_AB).
Defined.
