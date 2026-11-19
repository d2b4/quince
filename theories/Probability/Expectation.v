(** Random variables and expectation on a finite probability space. A
    random variable is a real function of the outcome; its expectation
    is the mass-weighted sum of its values. Expectation is linear,
    monotone, fixes constants, and on the indicator of an event is the
    probability of the event. A mass function [p] on {0, ..., n},
    non-negative with [sum p = 1], is a finite probability space on
    [Fin (S n)], and the expectation of [g] there is
    [sum_f_R0 (fun i => g i * p i) n], the defining formula of
    StatsBook/StatsLibPMF's [E_disc]; the layer table keeps Probability
    from importing StatsBook, so the agreement is stated with the
    formula.

    Original; Mathlib's Probability.ProbabilityMassFunction gave the
    statement shapes only.

    Contents:
    1. Expectation and its laws
    2. Indicators
    3. Mass functions on {0, ..., n}

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations RangeSum CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum
  FiniteSumRing.
From Quince.Reals Require Import Axioms Derived Order Inequalities Sum.
From Quince.Probability Require Import FiniteSpace.
Local Open Scope hierarchy_scope.

(** * 1. Expectation and its laws *)

Section Expectation.

  Definition random_variable `{ua : Univalence} (P : FinProbSpace) : Type := fp_outcome P -> R.

  Definition expect `{ua : Univalence}
      (P : FinProbSpace) (X : random_variable P) : R := fsum (fun w => X w * fp_mass P w).

  Lemma expect_plus `{ua : Univalence}
      (P : FinProbSpace)
      (X Y : random_variable P) : expect P (fun w => X w + Y w) = (expect P) X + (expect P) Y.
  Proof.
    unfold expect. refine (fsum_ext _ _ (fun w => _) @ fsum_plus _ _). cring_paths.
  Qed.

  Lemma expect_scal `{ua : Univalence}
      (P : FinProbSpace)
      (c : R) (X : random_variable P) : expect P (fun w => c * X w) = c * (expect P) X.
  Proof.
    unfold expect. refine (fsum_ext _ _ (fun w => _) @ (fsum_mult_l c _)^). cring_paths.
  Qed.

  Lemma expect_const `{ua : Univalence} (P : FinProbSpace) (c : R) : expect P (fun _ => c) = c.
  Proof.
    unfold expect. refine ((fsum_mult_l c (fp_mass P))^ @ _).
    rewrite (fp_mass_sum P). exact (Rmult_1_r c).
  Qed.

  Example expect_one `{ua : Univalence}
      (P : FinProbSpace) : expect P (fun _ => 1) = 1 := expect_const P 1.

  Lemma expect_le `{ua : Univalence}
      (P : FinProbSpace)
      (X Y : random_variable P) (h : forall w, X w ≤ Y w) : expect P X ≤ (expect P) Y.
  Proof.
    apply fsum_le. intro w. exact (Rmult_le_compat_r _ _ _ (fp_mass_nonneg P w) (h w)).
  Qed.

  Lemma expect_nonneg `{ua : Univalence}
      (P : FinProbSpace) (X : random_variable P) (h : forall w, 0 ≤ X w) : 0 ≤ (expect P) X.
  Proof. exact (Rle_rewrite_l (expect_const P 0) (expect_le P _ X h)). Qed.

  (** * 2. Indicators *)

  Definition indicator `{ua : Univalence}
      (P : FinProbSpace) (E : event P) : random_variable P := fun w => if E w then 1 else 0.

  Example indicator_full `{ua : Univalence}
      (P : FinProbSpace) (w : fp_outcome P) : indicator P (fun _ => true) w = 1 := idpath.

  Theorem expect_indicator `{ua : Univalence}
      (P : FinProbSpace) (E : event P) : expect P (indicator P E) = prob P E.
  Proof.
    unfold expect, prob, indicator. apply fsum_ext. intro w. destruct (E w); cring_paths.
  Qed.

End Expectation.

(** * 3. Mass functions on {0, ..., n} *)

Definition pmf_space `{ua : Univalence}
    (n : nat) (p : nat -> R) (hp : forall i, 0 ≤ p i) (hs : sum_f_R0 p n = 1)
  : FinProbSpace
  := Build_FinProbSpace (Fin (S n)) _ (fun k => p (fin_to_nat k))
       (Build_IsFinProbMass _ _ _ (fun k => hp _)
          (fsum_fin (S n) _ @ sum_fin_range p (S n) @ hs)).

Example pmf_space_mass `{ua : Univalence} (n : nat) (p : nat -> R) (hp : forall i, 0 ≤ p i)
  (hs : sum_f_R0 p n = 1) (k : Fin (S n))
  : fp_mass (pmf_space n p hp hs) k = p (fin_to_nat k) := idpath.

Theorem expect_pmf_space `{ua : Univalence} (n : nat) (p : nat -> R) (hp : forall i, 0 ≤ p i)
  (hs : sum_f_R0 p n = 1) (g : nat -> R)
  : expect (pmf_space n p hp hs) (fun k => g (fin_to_nat k)) = sum_f_R0 (fun i => g i * p i) n.
Proof. exact (fsum_fin (S n) _ @ sum_fin_range (fun i => g i * p i) (S n)). Qed.
