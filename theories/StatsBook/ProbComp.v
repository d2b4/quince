(** Probability of the complement.
    P(Ac) = 1 - P(A).
    StatProofBook P245 (prob-comp), for an event A. This file models no
    event: the probabilities are real numbers, P(A) + P(Ac) = 1 (from
    the third and second axioms in P245's proof) is a hypothesis, and
    what is proved is the rearrangement. For events the law is
    Probability/FiniteSpace's [prob_not] and
    Probability/ProbabilityMeasure's [prob_compl].

    Source: StatProofBook P245 (prob-comp), "Probability of the
    complement", Joram Soch, 2021-07-30,
    https://statproofbook.github.io/P/prob-comp.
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

Theorem prob_comp : forall P_A P_Ac : R,
  P_A + P_Ac = 1 ->
  P_Ac = 1 - P_A.
Proof.
  intros P_A P_Ac H.
  (* Rewrite 1 as P_A + P_Ac by H; then P_Ac = (P_A + P_Ac) - P_A. *)
  rewrite <- H. cring_paths.
Qed.

End Classical.
