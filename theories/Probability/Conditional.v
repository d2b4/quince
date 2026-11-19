(** Conditional probability and independence on a finite probability
    space. The probability of [A] given [B] is [P (A ∩ B) / P B]; for
    [P B > 0] it gives the product rule [P (A ∩ B) = P (A | B) P B].
    Splitting [A] along [B] and its complement gives the law of total
    probability, and the symmetry of [∩] gives Bayes' theorem. Two
    events are independent when [P (A ∩ B) = P A P B]; independence is
    symmetric, makes conditioning on [B] irrelevant, and passes to the
    complement of [B].

    Original; Mathlib's Probability.ConditionalProbability and
    Probability.Independence gave the statement shapes only.

    Contents:
    1. Splitting an event
    2. Conditional probability
    3. Independence

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Probability Require Import FiniteSpace.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Section Conditional.

  Context (P : FinProbSpace).

  (** * 1. Splitting an event *)

  Lemma prob_ext (A B : event P) (h : forall w, A w = B w) : prob P A = prob P B.
  Proof. apply fsum_ext. intro w. rewrite (h w). reflexivity. Qed.

  Lemma prob_split (A B : event P) : prob P A = prob P (ev_and P A B) + prob P (ev_and P A (ev_not P B)).
  Proof.
    unfold prob. refine (fsum_ext _ _ (fun w => _) @ fsum_plus _ _).
    unfold ev_and, ev_not. destruct (A w), (B w); cbn; cring_paths.
  Qed.

  Lemma prob_and_comm (A B : event P) : prob P (ev_and P A B) = prob P (ev_and P B A).
  Proof. apply prob_ext. intro w. unfold ev_and. destruct (A w), (B w); reflexivity. Qed.

  (** * 2. Conditional probability *)

  Definition cond_prob (A B : event P) : R := prob P (ev_and P A B) / prob P B.

  Example cond_prob_full (A : event P) : cond_prob A (fun _ => true) = prob P A.
  Proof.
    assert (e : prob P (ev_and P A (fun _ => true)) = prob P A).
    { apply prob_ext. intro w. unfold ev_and. destruct (A w); reflexivity. }
    unfold cond_prob. rewrite prob_full, e. cfield_paths.
  Qed.

  Lemma cond_prob_mult (A B : event P) (hB : 0 < prob P B)
    : prob P (ev_and P A B) = cond_prob A B * prob P B.
  Proof. unfold cond_prob. cfield_paths. exact (Rlt_neq _ hB). Qed.

  Theorem total_probability (A B : event P) (hB : 0 < prob P B) (hB' : 0 < prob P (ev_not P B))
    : prob P A = cond_prob A B * prob P B + cond_prob A (ev_not P B) * prob P (ev_not P B).
  Proof.
    refine (prob_split A B @ _).
    exact (ap011 plus (cond_prob_mult A B hB) (cond_prob_mult A (ev_not P B) hB')).
  Qed.

  Theorem bayes (A B : event P) (hA : 0 < prob P A) (hB : 0 < prob P B)
    : cond_prob B A = cond_prob A B * prob P B / prob P A.
  Proof.
    unfold cond_prob. rewrite (prob_and_comm B A).
    cfield_paths; repeat split; apply Rlt_neq; assumption.
  Qed.

  (** * 3. Independence *)

  Definition independent (A B : event P) : Type := prob P (ev_and P A B) = prob P A * prob P B.

  Example independent_full (A : event P) : independent A (fun _ => true).
  Proof.
    assert (e : prob P (ev_and P A (fun _ => true)) = prob P A).
    { apply prob_ext. intro w. unfold ev_and. destruct (A w); reflexivity. }
    unfold independent. rewrite prob_full, e. exact (Rmult_1_r _)^.
  Qed.

  Lemma independent_sym (A B : event P) : independent A B -> independent B A.
  Proof.
    unfold independent. intro h. refine ((prob_and_comm A B)^ @ h @ _). cring_paths.
  Qed.

  Lemma independent_cond (A B : event P) (hB : 0 < prob P B) (h : independent A B)
    : cond_prob A B = prob P A.
  Proof. unfold cond_prob. rewrite h. cfield_paths. exact (Rlt_neq _ hB). Qed.

  Theorem independent_not (A B : event P) : independent A B -> independent A (ev_not P B).
  Proof.
    unfold independent. intro h. rewrite (prob_not P B).
    assert (e : prob P (ev_and P A (ev_not P B)) = prob P A - prob P (ev_and P A B)).
    { refine (_ @ ap (fun w => w - prob P (ev_and P A B)) (prob_split A B)^). cring_paths. }
    rewrite e, h. cring_paths.
  Qed.

End Conditional.

End Classical.
