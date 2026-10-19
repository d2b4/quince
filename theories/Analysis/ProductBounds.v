(** Bounds on products of [1 ± aₙ], for Dvoretzky's theorem. On
    [[0, 1/2]], [exp (-2y) ≤ 1 - y], so [|ln (1 - y)| ≤ 2y]. With
    [aₙ ≥ 0], [∏ (1 + aₙ) ≤ exp (Σ aₙ)], so the products are bounded by
    [exp] of the sum when it converges. With [0 ≤ aₙ < 1] and [Σ aₙ]
    convergent, the products [∏ (1 - aₙ)] converge to a positive limit:
    from the index where [aₙ ≤ 1/2] the logarithms of the factors are
    summable, and the products are the exponentials of their sums. The
    tail of a convergent series converges. Example: a sum split after
    two terms.

    Re-proved from FormalML QLearn/Dvoretzky ([xm1_exp],
    [part_prod_n_le_h], [part_prod_n_le], [Rmult_le_mult_1],
    [prod_bounded_1], [exp_part_prod], [exp_part_prod_n],
    [Fprod_not_0], [pos1], [prod_exp_bound], [Fprod_B], [Fprod_B2];
    lines 197-700 read; Koundinya Vajjha, Avraham Shinnar, Barry Trager,
    Vasily Pestun, Nathan Fulton; IBM's FormalML project).
    Changes: [exp (-2y) ≤ 1 - y] on the explicit interval [[0, 1/2]],
    from [1 - 1/x ≤ ln x], rather than on some interval from a
    derivative; the positive limit of [∏ (1 - aₙ)] through the log sums
    of a tail and [Analysis/ProductLogSum], so merely existing, rather
    than through a decreasing sequence and classical limits; the bound
    on [∏ (1 + aₙ)] a real rather than a [Lim_seq] in [Rbar];
    [part_prod_n_le], [prod_bounded_1] and [exp_part_prod] are
    [Analysis/InfiniteProduct]'s [prod_range_le], [prod_range_le_1] and
    [exp_sum_range].

    Contents:
    1. The exponential below [1 - y]
    2. Tails of series
    3. Products of [1 + aₙ]
    4. Products of [1 - aₙ]
    5. Examples

    Layer: Analysis.
    Dependencies: InfiniteProduct, ProductLogSum, AbsoluteSeries,
    SquareSums, Exp, ExpDerivative, Ln, LnDerivative, Sequences,
    LimitAlgebra, LimitOrder, Series; Numbers Linarith; Reals Axioms,
    Ring, Order, Inequalities, Abs, Dist, Sum; Hierarchy Operations,
    Notations, RangeSum, OrderedRing; HoTT Basics, Types, Truncations,
    Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp ExpDerivative Ln LnDerivative Sequences LimitAlgebra
  LimitOrder Series AbsoluteSeries SquareSums InfiniteProduct ProductLogSum.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. The exponential below [1 - y] *)

Lemma exp_neg_two_le (y : R) (h0 : 0 ≤ y) (h1 : y ≤ / 2) : exp (- (2 * y)) ≤ 1 - y.
Proof.
  assert (p : 0 < 1 - y) by linarith.
  pose proof (ln_ineq_lower (1 - y) p) as l.
  assert (e : 1 + 2 * y - / (1 - y) = y * (1 - 2 * y) * / (1 - y)).
  { field_paths. exact (Rlt_Req_neq' _ p). }
  assert (q : 0 ≤ 1 - 2 * y) by linarith.
  pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ h0 q) (Rlt_le_incl _ _ (Rinv_pos _ p))) as r.
  rewrite <- e in r.
  rewrite <- (exp_ln (1 - y) p). apply exp_le. linarith.
Qed.

Lemma ln_one_minus_bound (y : R) (h0 : 0 ≤ y) (h1 : y ≤ / 2) : Rabs (ln (1 - y)) ≤ 2 * y.
Proof.
  assert (p : 0 < 1 - y) by linarith.
  assert (p1 : 1 - y ≤ 1) by linarith. pose proof (ln_le_0 (1 - y) p p1) as u.
  pose proof (exp_neg_two_le y h0 h1) as v. rewrite <- (exp_ln (1 - y) p) in v.
  pose proof (exp_le_inv _ _ v). apply Rabs_le; linarith.
Qed.

(** * 2. Tails of series *)

(** The first [k + m] terms: the first [m], then [k] more from [m]. *)
Lemma sum_range_split_tail (a : nat -> R) (k m : nat)
  : sum_range a (k + m) = sum_range a m + sum_range (fun i => a (i + m)%nat) k.
Proof.
  induction k as [| k IH].
  - change (sum_range a m = sum_range a m + 0). ring_paths.
  - change (sum_range a (k + m) + a (k + m)%nat
            = sum_range a m + (sum_range (fun i => a (i + m)%nat) k + a (k + m)%nat)).
    rewrite IH. ring_paths.
Qed.

Lemma infinite_sum_tail (a : nat -> R) (l : R) (hs : infinite_sum a l) (N : nat)
  : infinite_sum (fun k => a (k + N)%nat) (l - sum_range a N).
Proof.
  refine (Un_cv_ext (fun m => sum_f_R0 a (m + N) - sum_range a N) _ _ (fun m => _)
            (CV_minus _ _ _ _ (Un_cv_shift _ _ N hs) (Un_cv_const _))).
  change (sum_range a (S m + N) - sum_range a N = sum_range (fun k => a (k + N)%nat) (S m)).
  rewrite sum_range_split_tail. ring_paths.
Qed.

(** Partial sums of non-negative terms are at most the sum. *)
Lemma sum_range_le_lim (a : nat -> R) (h0 : forall k, 0 ≤ a k) (l : R) (hs : infinite_sum a l)
  (n : nat)
  : sum_range a n ≤ l.
Proof.
  refine (Un_cv_le (fun _ => sum_range a n) _ _ _ (Un_cv_const _) (Un_cv_shift _ _ n hs) (fun m => _)).
  exact (sum_range_le_leq a h0 n (S (m + n)) (leq_succ_r (leq_add_l n m))).
Qed.

(** * 3. Products of [1 + aₙ] *)

Lemma one_plus_le_exp (x : R) : 1 + x ≤ exp x.
Proof. pose proof (exp_sub_lin_nonneg x). linarith. Qed.

Lemma prod_one_plus_le_exp (a : nat -> R) (h0 : forall k, 0 ≤ a k) (n : nat)
  : prod_range (fun k => 1 + a k) n ≤ exp (sum_range a n).
Proof.
  rewrite exp_sum_range.
  refine (prod_range_le _ _ (fun k => _) (fun k => one_plus_le_exp _) n).
  pose proof (h0 k). linarith.
Qed.

Theorem prod_one_plus_bounded (a : nat -> R) (h0 : forall k, 0 ≤ a k) (l : R)
  (hs : infinite_sum a l) (n : nat)
  : prod_range (fun k => 1 + a k) n ≤ exp l.
Proof. exact (Rle_trans _ _ _ (prod_one_plus_le_exp a h0 n) (exp_le _ _ (sum_range_le_lim a h0 l hs n))). Qed.

(** * 4. Products of [1 - aₙ] *)

Section OneMinus.
  Context (a : nat -> R) (h0 : forall k, 0 ≤ a k) (h1 : forall k, a k < 1) (l : R)
    (hs : infinite_sum a l).

  (** From an index where the terms are at most [1/2], the log sums converge. *)
  Lemma log_sum_tail_cv (N : nat) (hN : forall k, a (k + N)%nat ≤ / 2)
    : {s : R & Un_cv (sum_range (fun k => ln (1 - a (k + N)%nat))) s}.
  Proof.
    destruct (sum_cv_compare (fun k => ln (1 - a (k + N)%nat)) (fun k => 2 * a (k + N)%nat)
                (fun k => ln_one_minus_bound _ (h0 _) (hN k)) _
                (infinite_sum_scal 2 _ _ (infinite_sum_tail a l hs N))) as [s c].
    exact (s; Un_cv_unshift_S _ _ c).
  Qed.

  Theorem prod_one_minus_lim_pos
    : merely {c : R & prod (0 < c) (Un_cv (prod_range (fun k => 1 - a k)) c)}.
  Proof.
    assert (pa : forall k, 0 < 1 - a k) by (intros k; pose proof (h1 k); linarith).
    refine (Trunc_functor (-1) _ (infinite_sum_cv_0 a l hs (/ 2) (Rinv_pos _ Rlt_0_2))).
    intros [N hN].
    assert (hb : forall k, a (k + N)%nat ≤ / 2).
    { intros k. pose proof (hN (k + N)%nat (leq_add_l N k)) as d. rewrite Rdist_0_r in d.
      exact (Rlt_le_incl _ _ (Rle_lt_trans _ _ _ (Rle_abs _) d)). }
    destruct (log_sum_tail_cv N hb) as [s c].
    pose proof (log_sum_lim_prod (fun k => 1 - a (k + N)%nat) (fun k => pa _) s c) as q.
    exists (prod_range (fun k => 1 - a k) N * exp s). split.
    - exact (Rmult_lt_0_compat _ _ (prod_range_pos _ pa N) (exp_pos s)).
    - refine (Un_cv_unshift _ _ N (Un_cv_ext _ _ _ (fun n => (prod_range_split _ n N)^) _)).
      exact (CV_scal _ _ _ q).
  Qed.
End OneMinus.

(** * 5. Examples *)

Example sum_range_split_tail_two (a : nat -> R)
  : sum_range a (2 + 1) = sum_range a 1 + (a 1%nat + a 2%nat).
Proof. rewrite sum_range_split_tail. cbn. ring_paths. Qed.
