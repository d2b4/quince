(** Absolutely convergent series. A convergent sequence is Cauchy; the
    partial sums of [f] move by at most as much as those of [|f|], so
    a series whose absolute values sum converges itself, by Cauchy
    completeness, and its sum is bounded by the sum of the absolute
    values. A series bounded termwise in absolute value by a convergent
    series converges absolutely: the comparison test. The tail of a
    convergent series from any index converges, and partial sums of
    non-negative terms are at most the sum.

    Original; Rocq Stdlib's Rseries.v and PartSum.v ([Cauchy_crit],
    [cv_cauchy_1], [Rabs_triang_gen], [sum_cv_maj]) gave the statement
    list only.

    Contents:
    1. Convergent sequences are Cauchy
    2. Partial sums over a block
    3. Absolute convergence and comparison
    4. Tails of series

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations RangeSum CRingTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist Pow
  Sum.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder CauchyComplete Series
  GeometricSeries.
Local Open Scope hierarchy_scope.

(** * 1. Convergent sequences are Cauchy *)

Lemma cv_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> R) (l : R) : Un_cv u l -> Cauchy_crit u.
Proof.
  intros hu eps he.
  refine (Trunc_functor (-1) _ (hu (eps / 2) (Rhalf_pos eps he))). intros [N hN].
  exists N. intros n m hn hm.
  refine (Rle_lt_trans _ _ _ (Rdist_tri _ _ l) _).
  rewrite (Rdist_sym l). refine (Rlt_rewrite_r (Rhalf_sum eps) _).
  exact (Rplus_lt_compat _ _ _ _ (hN n hn) (hN m hm)).
Qed.

(** * 2. Partial sums over a block *)

(** The terms [f (S n)], ..., [f (n + k)]. *)
Definition block_sum (f : nat -> R) (n k : nat) : R
  := sum_range (fun i => f (S (n + i))) k.

Example block_sum_0 (f : nat -> R) (n : nat) : block_sum f n 0 = 0 := idpath.

Lemma sum_f_R0_block `{ua : Univalence} (f : nat -> R) (n k : nat)
  : sum_f_R0 f (n + k) = sum_f_R0 f n + block_sum f n k.
Proof.
  induction k as [| k IH].
  - rewrite nat_add_zero_r. exact (Rplus_0_r _)^.
  - rewrite nat_add_succ_r. refine (ap (fun w => w + f (S (n + k))) IH @ _).
    exact (Rplus_assoc _ _ _)^.
Qed.

Lemma Rabs_sum_range_le `{lem : ExcludedMiddle} `{ua : Univalence} (g : nat -> R) (k : nat)
  : Rabs (sum_range g k) ≤ sum_range (fun i => Rabs (g i)) k.
Proof.
  induction k as [| k IH].
  - right. exact Rabs_R0.
  - exact (Rle_trans _ _ _ (Rabs_triang _ _) (Rplus_le_compat_r _ _ _ IH)).
Qed.

(** The same over [Fin m]. *)
Lemma Rabs_sum_fin_le `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (f : Fin m -> R)
  : Rabs (sum_fin m f) ≤ sum_fin m (fun j => Rabs (f j)).
Proof.
  induction m as [| m IH]; cbn.
  - right. exact Rabs_R0.
  - exact (Rle_trans _ _ _ (Rabs_triang _ _) (Rplus_le_compat_r _ _ _ (IH _))).
Qed.

(** Partial sums of [f] are no further apart than those of [g] when
    [|f| ≤ g]. *)
Lemma partial_sums_dist_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : nat -> R) (h : forall i, Rabs (f i) ≤ g i) (n m : nat)
  : Rdist (sum_f_R0 f n) (sum_f_R0 f m) ≤ Rdist (sum_f_R0 g n) (sum_f_R0 g m).
Proof.
  assert (key : forall n k, Rdist (sum_f_R0 f n) (sum_f_R0 f (n + k))
                            ≤ Rdist (sum_f_R0 g n) (sum_f_R0 g (n + k))).
  { intros p k. unfold Rdist. rewrite !sum_f_R0_block.
    rewrite (Rabs_minus_sym (sum_f_R0 f p)), (Rabs_minus_sym (sum_f_R0 g p)).
    assert (e : forall (F : nat -> R), sum_f_R0 F p + block_sum F p k - sum_f_R0 F p
                                       = block_sum F p k) by (intro F; cring_paths).
    rewrite !e.
    pose proof (fun i => Rle_trans _ _ _ (Rabs_pos _) (h i)) as g0.
    rewrite (Rabs_pos_eq (block_sum g p k) (sum_range_nonneg _ k (fun i _ => g0 _))).
    refine (Rle_trans _ _ _ (Rabs_sum_range_le _ k) _).
    exact (sum_range_le _ _ k (fun i _ => h _)). }
  destruct (leq_dichotomy n m) as [nm | mn].
  - pose proof (key n (m - n)%nat) as k. rewrite (nat_add_sub_r_cancel nm) in k. exact k.
  - pose proof (key m (n - m)%nat) as k.
    rewrite (nat_add_sub_r_cancel (leq_trans (leq_succ_r (leq_refl m)) mn)) in k.
    rewrite (Rdist_sym (sum_f_R0 f n)), (Rdist_sym (sum_f_R0 g n)). exact k.
Qed.

(** * 3. Absolute convergence and comparison *)

Lemma cauchy_compare `{lem : ExcludedMiddle} `{ua : Univalence}
  (u v : nat -> R) (h : forall n m, Rdist (u n) (u m) ≤ Rdist (v n) (v m))
  : Cauchy_crit v -> Cauchy_crit u.
Proof.
  intros hv eps he. refine (Trunc_functor (-1) _ (hv eps he)). intros [N hN].
  exists N. intros n m hn hm. exact (Rle_lt_trans _ _ _ (h n m) (hN n m hn hm)).
Qed.

Lemma cauchy_merely `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> R) : merely (Cauchy_crit u) -> Cauchy_crit u.
Proof. intros hc eps he. exact (Trunc_rec (fun c => c eps he) hc). Qed.

Lemma sum_cauchy_compare `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : nat -> R) (h : forall i, Rabs (f i) ≤ g i) (l : R)
  : infinite_sum g l -> Cauchy_crit (fun n => sum_f_R0 f n).
Proof. intro hg. exact (cauchy_compare _ _ (partial_sums_dist_le f g h) (cv_cauchy _ _ hg)). Qed.

(** The comparison test: [|f| ≤ g] with [g] summable. *)
Theorem sum_cv_compare `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : nat -> R) (h : forall i, Rabs (f i) ≤ g i) (l : R)
  : infinite_sum g l -> {s : R & infinite_sum f s}.
Proof. intro hg. exact (R_complete _ (sum_cauchy_compare f g h l hg)). Qed.

(** Absolute convergence implies convergence. *)
Theorem sum_cv_abs `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) (l : R)
  : infinite_sum (fun i => Rabs (f i)) l -> {s : R & infinite_sum f s}.
Proof. exact (sum_cv_compare f _ (fun i => Rle_refl _) l). Qed.

(** The sum is bounded by the sum of the absolute values. *)
Lemma sum_abs_le `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) (s l : R)
  : infinite_sum f s -> infinite_sum (fun i => Rabs (f i)) l -> Rabs s ≤ l.
Proof.
  intros hs hl.
  refine (Un_cv_le _ _ _ _ (cv_cvabs _ _ hs) hl (fun n => _)).
  exact (Rabs_sum_range_le f (S n)).
Qed.

(** The geometric series converges absolutely inside the unit disc. *)
Example geometric_abs `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (h : Rabs x < 1)
  : infinite_sum (fun i => Rabs (pow x i)) (/ (1 - Rabs x)).
Proof.
  refine (Un_cv_ext _ _ _ (fun n => sum_eq _ _ n (fun i _ => (pow_abs x i)^)) _).
  exact (GP_infinite (Rabs x) (Rlt_rewrite_l (Rabs_Rabsolu x)^ h)).
Qed.

(** * 4. Tails of series *)

Lemma infinite_sum_tail `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (l : R) (hs : infinite_sum a l) (N : nat)
  : infinite_sum (fun k => a (k + N)%nat) (l - sum_range a N).
Proof.
  refine (Un_cv_ext (fun m => sum_f_R0 a (m + N) - sum_range a N) _ _ (fun m => _)
            (CV_minus _ _ _ _ (Un_cv_shift _ _ N hs) (Un_cv_const _))).
  change (sum_range a (S m + N) - sum_range a N = sum_range (fun k => a (k + N)%nat) (S m)).
  rewrite sum_range_add_tail. cring_paths.
Qed.

(** Partial sums of non-negative terms are at most the sum. *)
Lemma sum_range_le_lim `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (h0 : forall k, 0 ≤ a k) (l : R) (hs : infinite_sum a l)
  (n : nat)
  : sum_range a n ≤ l.
Proof.
  refine (Un_cv_le (fun _ => sum_range a n) _ _ _ (Un_cv_const _) (Un_cv_shift _ _ n hs) (fun m => _)).
  exact (Rle_rewrite_r (sum_range_add_tail a (S m) n)^
           (Rle_plus_nonneg _ _ (sum_range_nonneg _ (S m) (fun i _ => h0 _)))).
Qed.

Example sum_range_add_tail_two `{ua : Univalence} (a : nat -> R)
  : sum_range a (2 + 1) = sum_range a 1 + (a 1%nat + a 2%nat).
Proof. rewrite sum_range_add_tail. cbn. cring_paths. Qed.
