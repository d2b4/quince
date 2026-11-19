(** Series of reals: [infinite_sum f l] holds when the partial sums
    [sum_f_R0 f n] converge to [l]. The sum is unique; sums, opposites,
    differences and scalar multiples of convergent series converge to
    the corresponding sums; a series of non-negative terms has a
    non-negative sum and termwise comparison of two convergent series
    compares their sums; the terms of a convergent series tend to zero.
    The comparison test for convergence needs completeness and is not
    here.

    Original. The statements follow Rocq Stdlib's Rfunctions.v
    ([infinite_sum]) and PartSum.v in name where a name exists there;
    nothing is copied, the proofs are one application each of Reals/Sum
    and the limit files.

    Contents:
    1. [infinite_sum]; uniqueness and linearity
    2. Order
    3. The terms tend to zero

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Ring RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities Dist Sum.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder.
Local Open Scope hierarchy_scope.

(** * 1. [infinite_sum]; uniqueness and linearity *)

Definition infinite_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : nat -> R) (l : R) : Type := Un_cv (fun n => sum_f_R0 f n) l.

Example infinite_sum_zero `{lem : ExcludedMiddle} `{ua : Univalence} : infinite_sum (fun _ => 0) 0.
Proof.
  refine (Un_cv_ext (fun _ => 0) _ _ _ (Un_cv_const 0)). intro n.
  refine (_ @ (sum_cte zero n)^). cring_paths.
Qed.

Lemma infinite_sum_unique `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) (l1 l2 : R)
  : infinite_sum f l1 -> infinite_sum f l2 -> l1 = l2.
Proof. exact (UL_sequence _ l1 l2). Qed.

Lemma infinite_sum_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : nat -> R) (l : R) (h : forall i, f i = g i)
  : infinite_sum f l -> infinite_sum g l.
Proof. exact (Un_cv_ext _ _ l (fun n => sum_eq f g n (fun i _ => h i))). Qed.

Lemma infinite_sum_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : nat -> R) (l m : R)
  : infinite_sum f l -> infinite_sum g m -> infinite_sum (fun i => f i + g i) (l + m).
Proof.
  intros Hf Hg. exact (Un_cv_ext _ _ _ (fun n => (plus_sum f g n)^) (CV_plus _ _ _ _ Hf Hg)).
Qed.

Lemma infinite_sum_scal `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (f : nat -> R) (l : R)
  : infinite_sum f l -> infinite_sum (fun i => c * f i) (c * l).
Proof.
  intro Hf. exact (Un_cv_ext _ _ _ (fun n => (sum_f_R0_scal f n c)^) (CV_scal c _ _ Hf)).
Qed.

Lemma infinite_sum_opp `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) (l : R)
  : infinite_sum f l -> infinite_sum (fun i => - f i) (- l).
Proof.
  intro Hf. exact (Un_cv_ext _ _ _ (fun n => (sum_range_neg f (S n))^) (CV_opp _ _ Hf)).
Qed.

Lemma infinite_sum_minus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : nat -> R) (l m : R)
  : infinite_sum f l -> infinite_sum g m -> infinite_sum (fun i => f i - g i) (l - m).
Proof.
  intros Hf Hg. exact (Un_cv_ext _ _ _ (fun n => (minus_sum f g n)^) (CV_minus _ _ _ _ Hf Hg)).
Qed.

(** * 2. Order *)

Lemma infinite_sum_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) (l : R)
  : (forall n, 0 ≤ f n) -> infinite_sum f l -> 0 ≤ l.
Proof. intros H Hf. exact (Un_cv_ge_const _ _ 0 Hf (fun n => cond_pos_sum f n H)). Qed.

Lemma infinite_sum_le `{lem : ExcludedMiddle} `{ua : Univalence} (f g : nat -> R) (l m : R)
  : (forall n, f n ≤ g n) -> infinite_sum f l -> infinite_sum g m -> l ≤ m.
Proof.
  intros H Hf Hg. exact (Un_cv_le _ _ _ _ Hf Hg (fun n => sum_Rle f g n (fun i _ => H i))).
Qed.

(** * 3. The terms tend to zero *)

Lemma infinite_sum_cv_0 `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : nat -> R) (l : R) : infinite_sum f l -> Un_cv f 0.
Proof.
  intro Hf. apply Un_cv_unshift_S.
  refine (Un_cv_ext (fun n => sum_f_R0 f (S n) - sum_f_R0 f n) _ _ _ _).
  - intro n. rewrite (tech5 f n). cring_paths.
  - refine (transport (fun w => Un_cv _ w) _ (CV_minus _ _ l l (Un_cv_shift_S _ l Hf) Hf)).
    cring_paths.
Qed.
