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

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

Theorem prob_comp : forall P_A P_Ac : R,
  P_A + P_Ac = 1 ->
  P_Ac = 1 - P_A.
Proof.
  intros P_A P_Ac H.
  (* Rewrite H as P_Ac = 1 - P_A by subtracting P_A *)
  apply Req_paths.
  apply paths_Req in H.
  (* From H: Req (P_A + P_Ac) 1, derive Req P_Ac (1 - P_A).
     Equivalently: Req (P_Ac - (1 - P_A)) 0, which ring can verify
     given that (P_A + P_Ac) - 1 = 0 from H. *)
  assert (Hsub : Req (P_A + P_Ac - 1) 0).
  { rewrite H. ring. }
  (* Now: P_Ac - (1 - P_A) = P_A + P_Ac - 1 = 0, so P_Ac = 1 - P_A *)
  assert (Hgoal : Req (P_Ac - (1 - P_A)) 0).
  { assert (Heq : Req (P_Ac - (1 - P_A)) (P_A + P_Ac - 1)) by ring.
    rewrite Heq. exact Hsub. }
  (* From Req (P_Ac - (1 - P_A)) 0, deduce Req P_Ac (1 - P_A) *)
  assert (Hfinal : Req (P_Ac - (1 - P_A) + (1 - P_A)) (0 + (1 - P_A))).
  { rewrite Hgoal. ring. }
  assert (Hlhs : Req (P_Ac - (1 - P_A) + (1 - P_A)) P_Ac) by ring.
  assert (Hrhs : Req (0 + (1 - P_A)) (1 - P_A)) by ring.
  rewrite Hlhs in Hfinal. rewrite Hrhs in Hfinal. exact Hfinal.
Qed.
