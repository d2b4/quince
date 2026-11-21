(** Monotonicity of the expected value.
    If X <= Y then E[X] <= E[Y].
    StatProofBook P54 (mean-mono), for random variables. This file
    models no variable: the expectations are real numbers, and it
    proves the last step of P54's proof, E(X) <= E(Y) from
    E(Y - X) = E(Y) - E(X) (linearity, P53) and E(Y - X) >= 0
    (non-negativity, P52), both taken as hypotheses.

    Source: StatProofBook P54 (mean-mono), "Monotonicity of the expected
    value", Joram Soch, 2020-02-17,
    https://statproofbook.github.io/P/mean-mono.
    Layer: StatsBook.
    Provenance: StatProofBook; module P54 (mean-mono); commit
    c93146bfb023d90e0f1037d48b88bf354e87494a; 15 upstream lines; adapted.

    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the last step of the stated theorem's proof);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order.
Local Open Scope hierarchy_scope.

Theorem mean_mono `{ua : Univalence} : forall E_X E_Y E_YmX : R,
  E_YmX = E_Y - E_X ->
  0 ≤ E_YmX ->
  E_X ≤ E_Y.
Proof.
  intros E_X E_Y E_YmX H H0.
  rewrite H in H0.
  pose proof (Rplus_le_compat_l E_X 0 (E_Y + (- E_X)) H0) as H1.
  refine (transport (fun w => w ≤ _) (Rplus_0_r E_X) _).
  refine (transport (fun w => _ ≤ w) _ H1).
  cring_paths.
Qed.
