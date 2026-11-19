(** Addition law of probability.
    P(A union B) = P(A) + P(B) - P(A inter B).
    StatProofBook P247 (prob-add), for events A and B. This file models
    no event: the probabilities are real numbers, the two instances of
    the third axiom in P247's proof, P(A u B) = P(A) + P(B \ A) and
    P(B) = P(B \ A) + P(A n B), are hypotheses, and what is proved is
    the last step. For events of a finite probability space the law is
    Probability/FiniteSpace's [prob_or_and].

    Source: StatProofBook P247 (prob-add), "Addition law of
    probability", Joram Soch, 2021-07-30,
    https://statproofbook.github.io/P/prob-add.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the last step of the stated theorem's proof);
    see the LICENSE file in this directory and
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

Theorem prob_add : forall P_A P_B P_AuB P_BmA P_AnB : R,
  P_AuB = P_A + P_BmA ->
  P_B = P_BmA + P_AnB ->
  P_AuB = P_A + P_B - P_AnB.
Proof.
  intros P_A P_B P_AuB P_BmA P_AnB H1 H2.
  (* H1: P_AuB = P_A + P_BmA, H2: P_B = P_BmA + P_AnB *)
  (* Goal: P_AuB = P_A + P_B - P_AnB *)
  (* P_AuB = P_A + P_BmA [H1]
           = P_A + (P_B - P_AnB) [since P_BmA = P_B - P_AnB from H2]
           = P_A + P_B - P_AnB [ring] *)
  transitivity (P_A + P_BmA).
  - exact H1.
  - (* Need: P_BmA = P_B - P_AnB from H2: P_B = P_BmA + P_AnB *)
    assert (H3 : P_BmA = P_B - P_AnB).
    { transitivity (- P_AnB + (P_BmA + P_AnB)).
      - cring_paths.
      - transitivity (- P_AnB + P_B).
        + exact (ap (fun w => - P_AnB + w) H2^).
        + cring_paths. }
    transitivity (P_A + (P_B - P_AnB)).
    + exact (ap (fun w => P_A + w) H3).
    + cring_paths.
Qed.

End Classical.
