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
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the last step of the stated theorem's proof);
    see the LICENSE file in this directory and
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
  cring_paths.
Qed.

End Classical.
