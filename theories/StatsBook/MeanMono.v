(** Monotonicity of the expected value.
    StatProofBook P54 (mean-mono).
    If X <= Y then E[X] <= E[Y].

    Source: StatProofBook P54 (mean-mono), "Monotonicity of the expected
    value", Joram Soch, 2020-02-17,
    https://statproofbook.github.io/P/mean-mono.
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

Theorem mean_mono : forall E_X E_Y E_YmX : R,
  E_YmX = E_Y - E_X ->
  0 ≤ E_YmX ->
  E_X ≤ E_Y.
Proof.
  intros E_X E_Y E_YmX H H0.
  rewrite H in H0.
  pose proof (Rplus_le_compat_l E_X 0 (E_Y + (- E_X)) H0) as H1.
  refine (transport (fun w => w ≤ _) (Rplus_0_r E_X) _).
  refine (transport (fun w => _ ≤ w) _ H1).
  ring_paths.
Qed.
