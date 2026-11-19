(** The empirical mass function of finitely many samples. For samples
    [y 0, ..., y n] of a type [A], the mass function [emp_pmf n y] puts
    weight [1 / (n + 1)] on each sample, repeated samples adding up;
    its expectation of [f] is the sample mean
    [(f (y 0) + ... + f (y n)) / (n + 1)]. It is the plug-in estimate of
    a distribution from [n + 1] draws, as a generative model gives them.
    Example: two samples [a] and [b] give [f] the expectation
    [(f a + f b) / 2].

    Original; nothing copied.

    Contents:
    1. Weighted lists of samples
    2. The empirical mass function and its expectation
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Ring.
From Quince.MDP Require Import Pmf PmfExpectation.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Weighted lists of samples *)

(** The samples [y 0, ..., y (n - 1)], each with weight [c], last first. *)
Fixpoint emp_outcomes {A : Type} (c : R) (y : nat -> A) (n : nat) : list (R * A)
  := match n with O => nil | S n => (c, y n) :: emp_outcomes c y n end.

Lemma emp_outcomes_weight {A : Type} (c : R) (y : nat -> A) (n : nat)
  : weight_sum (emp_outcomes c y n) = c * INR n.
Proof.
  induction n as [| n IH].
  - change (0 = c * 0). cring_paths.
  - change (c + weight_sum (emp_outcomes c y n) = c * (1 + INR n)). rewrite IH. cring_paths.
Qed.

Lemma emp_outcomes_nonneg {A : Type} (c : R) (hc : 0 ≤ c) (y : nat -> A) (n : nat)
  : for_all nonneg_weight (emp_outcomes c y n).
Proof. induction n as [| n IH]; [exact tt | exact (hc, IH)]. Qed.

Lemma emp_outcomes_expect {A : Type} (c : R) (y : nat -> A) (n : nat) (f : A -> R)
  : outcome_expect (emp_outcomes c y n) f = c * sum_range (fun k => f (y k)) n.
Proof.
  induction n as [| n IH].
  - change (0 = c * 0). cring_paths.
  - change (f (y n) * c + outcome_expect (emp_outcomes c y n) f
            = c * (sum_range (fun k => f (y k)) n + f (y n))).
    rewrite IH. cring_paths.
Qed.

(** * 2. The empirical mass function and its expectation *)

Definition emp_pmf {A : Type} (n : nat) (y : nat -> A) : Pmf A
  := Build_Pmf (emp_outcomes (/ INR (S n)) y (S n))
       (emp_outcomes_nonneg _ (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos n))) y (S n))
       (emp_outcomes_weight _ y (S n) @ Rinv_l_left _ (Rlt_neq _ (INR_S_pos n))).

Theorem emp_pmf_expect {A : Type} (n : nat) (y : nat -> A) (f : A -> R)
  : pmf_expect (emp_pmf n y) f = / INR (S n) * sum_range (fun k => f (y k)) (S n).
Proof. exact (emp_outcomes_expect _ y (S n) f). Qed.

(** * 3. Examples *)

Example emp_pmf_two {A : Type} (a b : A) (f : A -> R)
  : pmf_expect (emp_pmf 1 (fun k => match k with O => a | _ => b end)) f
    = / INR 2 * (0 + f a + f b).
Proof. exact (emp_pmf_expect 1 _ f). Qed.

End Classical.
