(** The powers of a real of absolute value below one tend to zero
    ([pow_lt_1_zero]). For a positive base [a < 1], write [a (1 + h) = 1]
    with [h > 0]; Bernoulli's inequality bounds [pow a (S n)] by
    [/ h * / INR (S n)], which tends to zero by the Archimedean limit,
    and the squeeze theorem concludes; the general base reduces to its
    absolute value, a zero base to the constant sequence.

    Original. The statement follows Rocq Stdlib's Rfunctions.v
    ([pow_lt_1_zero]) with the conclusion as [Un_cv]; nothing is
    copied.

    Contents:
    1. Bounds from Bernoulli's inequality
    2. [pow_lt_1_zero]

    Layer: Analysis.
    Dependencies: Sequences, LimitAlgebra, LimitOrder, Reals Axioms, Derived,
    Ring, Order, Inequalities, Abs, Dist, Pow, Archimedean, Hierarchy
    Operations and Notations, HoTT Basics, Types, Truncations,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist Pow Archimedean.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. Bounds from Bernoulli's inequality *)

Lemma Rle_inv_of_mult_le (P Q : R) : 0 ≤ P -> 0 < Q -> P * Q ≤ 1 -> P ≤ / Q.
Proof.
  intros HP HQ H.
  refine (Rle_rewrite_l _ (Rle_rewrite_r _
            (Rmult_le_compat_r (/ Q) _ _ (Rlt_le_incl _ _ (Rinv_pos Q HQ)) H))); field_lra.
Qed.

(** With [a * (1 + h) = 1]: [a^m (m h) ≤ a^m (1 + m h) ≤ a^m (1 + h)^m = 1]. *)
Lemma pow_mult_bound (a h : R) (m : nat) (Ha : 0 ≤ a) (Hh : 0 ≤ h) (E : a * (1 + h) = 1)
  : pow a m * (INR m * h) ≤ 1.
Proof.
  refine (Rle_trans _ (pow a m * pow (1 + h) m) _ _ _).
  - apply Rmult_le_compat_l. 1: exact (pow_le a m Ha).
    refine (Rle_trans _ _ _ _ (pow_bernoulli h m Hh)).
    exact (Rle_rewrite_l (Rplus_0_l _) (Rplus_le_compat_r 0 1 _ (Rlt_le_incl _ _ Rlt_0_1))).
  - right. exact ((pow_mult_distrib a (one + h) m)^ @ ap (fun w => pow w m) E @ pow_1_l m).
Qed.

(** * 2. [pow_lt_1_zero] *)

Lemma pow_mult_inv (x r : R) (hr : 0 < r) (n : nat)
  : pow x n * / pow r n = pow (x / r) n.
Proof.
  induction n as [| n IH].
  - change (1 * / 1 = (1 : R)). pose proof Rlt_0_1. field_lra.
  - change (x * pow x n * / (r * pow r n) = x / r * pow (x / r) n). rewrite <- IH.
    pose proof (pow_lt _ n hr). field_lra.
Qed.

Lemma pow_lt_1_zero_pos (a : R) (Ha : 0 < a) (Ha1 : a < 1) : Un_cv (fun n => pow a n) 0.
Proof.
  pose proof Rlt_0_1 as H01.
  pose (h := / a - 1).
  assert (Hh : 0 < h).
  { apply Rlt_minus_pos. refine (Rlt_rewrite_l _ (Rinv_lt_contravar a 1 Ha Ha1)). field_lra. }
  assert (E : a * (1 + h) = 1).
  { unfold h. refine (_ @ Rinv_l a (Rlt_neq a Ha)). ring_paths. }
  apply Un_cv_unshift_S.
  refine (Un_cv_squeeze (fun _ => 0) _ (fun n => / h * / INR (S n)) 0 (Un_cv_const 0) _ _ _).
  - refine (transport (fun w => Un_cv _ w) _ (CV_scal (/ h) _ 0 Un_cv_inv_INR)). ring_paths.
  - intro n. exact (pow_le a (S n) (Rlt_le_incl _ _ Ha)).
  - intro n. pose proof (INR_S_pos n) as Hn.
    refine (Rle_rewrite_r _ (Rle_inv_of_mult_le (pow a (S n)) (INR (S n) * h)
              (pow_le _ _ (Rlt_le_incl _ _ Ha)) (Rmult_lt_0_compat _ _ Hn Hh)
              (pow_mult_bound a h (S n) (Rlt_le_incl _ _ Ha) (Rlt_le_incl _ _ Hh) E))).
    field_lra.
Qed.

Lemma Un_cv_abs_0 (u : nat -> R) : Un_cv (fun n => Rabs (u n)) 0 -> Un_cv u 0.
Proof.
  intros Hu eps Heps.
  refine (Trunc_rec _ (Hu eps Heps)). intros [N HN]. apply tr. exists N. intros n Hn.
  refine (Rlt_rewrite_l _ (HN n Hn)).
  exact (Rdist_0_r _ @ Rabs_Rabsolu _ @ (Rdist_0_r _)^).
Qed.

Lemma pow_lt_1_zero (x : R) : Rabs x < 1 -> Un_cv (fun n => pow x n) 0.
Proof.
  intro Hx. apply Un_cv_abs_0.
  refine (Un_cv_ext (fun n => pow (Rabs x) n) _ _ (fun n => (pow_abs x n)^) _).
  destruct (Rabs_pos x) as [Hpos | Hzero].
  - exact (pow_lt_1_zero_pos (Rabs x) Hpos Hx).
  - apply Un_cv_unshift_S.
    refine (Un_cv_ext (fun _ => 0) _ _ _ (Un_cv_const 0)). intro n.
    refine (_ @ ap (fun w => w * pow (Rabs x) n) Hzero). ring_paths.
Qed.
