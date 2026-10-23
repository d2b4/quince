(** Monotonicity of probability.
    StatProofBook P243 (prob-mon).
    A ⊆ B -> P(A) <= P(B).

    Source: StatProofBook P243 (prob-mon), "Monotonicity of probability",
    Joram Soch, 2021-07-30, https://statproofbook.github.io/P/prob-mon.
    Layer: StatsBook.
    Dependencies: Hierarchy Operations, Notations; Reals Axioms, Derived, Ring,
        Order; HoTT Basics, Types.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order.
Local Open Scope hierarchy_scope.

Theorem prob_mon : forall P_A P_B P_BminusA : R,
  P_B = P_A + P_BminusA ->
  0 ≤ P_BminusA ->
  P_A ≤ P_B.
Proof.
  intros P_A P_B P_BminusA Hsum Hnonneg.
  refine (transport (fun w => P_A ≤ w) Hsum^ _).
  exact (Rle_plus_nonneg P_A P_BminusA Hnonneg).
Qed.
