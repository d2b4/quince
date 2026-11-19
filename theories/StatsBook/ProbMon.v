(** Monotonicity of probability.
    StatProofBook P243 (prob-mon), whose theorem is
    A ⊆ B -> p(A) <= p(B) for a probability. This file proves the last
    step of P243's proof for probabilities as real numbers: from
    P(B) = P(A) + P(B \ A), which the page draws from the third axiom
    and which is a hypothesis here, and 0 <= P(B \ A), it concludes
    P(A) <= P(B).

    Source: StatProofBook P243 (prob-mon), "Monotonicity of probability",
    Joram Soch, 2021-07-30, https://statproofbook.github.io/P/prob-mon.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Order.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem prob_mon : forall P_A P_B P_BminusA : R,
  P_B = P_A + P_BminusA ->
  0 ≤ P_BminusA ->
  P_A ≤ P_B.
Proof.
  intros P_A P_B P_BminusA Hsum Hnonneg.
  refine (transport (fun w => P_A ≤ w) Hsum^ _).
  exact (Rle_plus_nonneg P_A P_BminusA Hnonneg).
Qed.

End Classical.
