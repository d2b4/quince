(** The algebra of limits: sums, opposites, differences, scalar
    multiples and absolute values of convergent sequences converge to
    the corresponding operations on the limits; a convergent sequence
    is bounded; products converge.

    Original. The statements follow Rocq Stdlib's SeqProp.v in name
    ([CV_plus], [CV_opp], [CV_minus], [CV_mult], [cv_cvabs]); nothing
    is copied, the proofs are written against Sequences.v and Reals/.

    Contents:
    1. Sums, opposites, differences, absolute values
    2. Scalar multiples
    3. Boundedness and products

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Analysis Require Import Sequences.
Local Open Scope hierarchy_scope.

(** * 1. Sums, opposites, differences, absolute values *)

Lemma CV_plus `{lem : ExcludedMiddle} `{ua : Univalence} (u v : nat -> R) (l m : R)
  : Un_cv u l -> Un_cv v m -> Un_cv (fun n => u n + v n) (l + m).
Proof.
  intros Hu Hv eps Heps.
  refine (Trunc_rec _ (Hu (eps / 2) (Rhalf_pos eps Heps))). intros [N1 HN1].
  refine (Trunc_rec _ (Hv (eps / 2) (Rhalf_pos eps Heps))). intros [N2 HN2].
  apply tr. exists (nat_max N1 N2). intros n Hn.
  refine (Rle_lt_trans _ _ _ (Rdist_plus _ _ _ _) _).
  refine (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ _ _)).
  - exact (HN1 n (leq_trans (leq_nat_max_l N1 N2) Hn)).
  - exact (HN2 n (leq_trans (leq_nat_max_r N1 N2) Hn)).
Qed.

Lemma CV_opp `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> R) (l : R) : Un_cv u l -> Un_cv (fun n => - u n) (- l).
Proof.
  intros Hu eps Heps.
  refine (Trunc_rec _ (Hu eps Heps)). intros [N HN]. apply tr. exists N. intros n Hn.
  exact (Rlt_rewrite_l (Rdist_opp (u n) l)^ (HN n Hn)).
Qed.

Lemma CV_minus `{lem : ExcludedMiddle} `{ua : Univalence} (u v : nat -> R) (l m : R)
  : Un_cv u l -> Un_cv v m -> Un_cv (fun n => u n - v n) (l - m).
Proof.
  intros Hu Hv. exact (CV_plus u (fun n => - v n) l (- m) Hu (CV_opp v m Hv)).
Qed.

Lemma cv_cvabs `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> R) (l : R) : Un_cv u l -> Un_cv (fun n => Rabs (u n)) (Rabs l).
Proof.
  intros Hu eps Heps.
  refine (Trunc_rec _ (Hu eps Heps)). intros [N HN]. apply tr. exists N. intros n Hn.
  exact (Rle_lt_trans _ _ _ (Rabs_triang_inv2 (u n) l) (HN n Hn)).
Qed.

(** * 2. Scalar multiples *)

(** A product of a bounded factor and a small one is small. *)
Lemma Rmult_bound_lt `{lem : ExcludedMiddle} `{ua : Univalence}
  (M x d e : R) : 0 < M -> x ≤ M -> 0 ≤ d -> d < e / M -> x * d < e.
Proof.
  intros HM Hx Hd Hde.
  refine (Rle_lt_trans _ (M * d) _ (Rmult_le_compat_r d x M Hd Hx) _).
  refine (Rlt_rewrite_r _ (Rmult_lt_compat_l M d (e / M) HM Hde)). cfield_lra.
Qed.

Lemma Rabs_plus_1_pos `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) : 0 < Rabs c + 1.
Proof. exact (Rle_lt_trans 0 (Rabs c) _ (Rabs_pos c) (Rlt_plus_pos _ _ Rlt_0_1)). Qed.

Lemma CV_scal `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : R) (u : nat -> R) (l : R) : Un_cv u l -> Un_cv (fun n => c * u n) (c * l).
Proof.
  intros Hu eps Heps.
  refine (Trunc_rec _ (Hu (eps / (Rabs c + 1)) (Rdiv_pos _ _ Heps (Rabs_plus_1_pos c)))).
  intros [N HN]. apply tr. exists N. intros n Hn.
  refine (Rlt_rewrite_l (Rdist_mult_l c (u n) l)^ _).
  exact (Rmult_bound_lt _ _ _ _ (Rabs_plus_1_pos c) (Rlt_le_incl _ _ (Rlt_plus_pos _ _ Rlt_0_1))
           (Rdist_pos _ _) (HN n Hn)).
Qed.

(** * 3. Boundedness and products *)

Lemma Un_cv_bounded `{lem : ExcludedMiddle} `{ua : Univalence} (u : nat -> R) (l : R)
  : Un_cv u l -> merely {M : R & ((0 < M) * (forall n, Rabs (u n) ≤ M))%type}.
Proof.
  intro Hu.
  refine (Trunc_rec _ (Hu 1 Rlt_0_1)). intros [N HN].
  apply tr. exists (Rmax (fold_range Rmax 0 (fun k => Rabs (u k)) N) (Rabs l + 1)). split.
  - exact (Rlt_le_trans 0 _ _ (Rabs_plus_1_pos l) (Rmax_r _ _)).
  - intro n. destruct (leq_dichotomy N n) as [Hn | Hn].
    + refine (Rle_trans _ (Rabs l + 1) _ _ (Rmax_r _ _)). apply Rlt_le_incl.
      refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_r _ _ (Rabs l)
                (Rle_lt_trans _ _ _ (Rabs_triang_inv (u n) l) (HN n Hn))))); cring_paths.
    + exact (Rle_trans _ _ _ (fold_range_Rmax_le (fun k => Rabs (u k)) N n Hn) (Rmax_l _ _)).
Qed.

Lemma CV_mult `{lem : ExcludedMiddle} `{ua : Univalence} (u v : nat -> R) (l m : R)
  : Un_cv u l -> Un_cv v m -> Un_cv (fun n => u n * v n) (l * m).
Proof.
  intros Hu Hv eps Heps.
  refine (Trunc_rec _ (Un_cv_bounded u l Hu)). intros [M [HM HuM]].
  refine (Trunc_rec _ (Hv (eps / 2 / M) (Rdiv_pos _ _ (Rhalf_pos eps Heps) HM))).
  intros [N1 HN1].
  refine (Trunc_rec _ (Hu (eps / 2 / (Rabs m + 1))
                          (Rdiv_pos _ _ (Rhalf_pos eps Heps) (Rabs_plus_1_pos m)))).
  intros [N2 HN2].
  apply tr. exists (nat_max N1 N2). intros n Hn.
  refine (Rle_lt_trans _ _ _ (Rdist_mult_bound (u n) (v n) l m) _).
  refine (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ _ _)).
  - exact (Rmult_bound_lt M _ _ _ HM (HuM n) (Rdist_pos _ _)
             (HN1 n (leq_trans (leq_nat_max_l N1 N2) Hn))).
  - exact (Rmult_bound_lt (Rabs m + 1) _ _ _ (Rabs_plus_1_pos m)
             (Rlt_le_incl _ _ (Rlt_plus_pos _ _ Rlt_0_1)) (Rdist_pos _ _)
             (HN2 n (leq_trans (leq_nat_max_r N1 N2) Hn))).
Qed.
