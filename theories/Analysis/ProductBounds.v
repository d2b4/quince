(** Bounds on products of [1 ± aₙ], for Dvoretzky's theorem. On
    [[0, 1/2]], [exp (-2y) ≤ 1 - y], so [|ln (1 - y)| ≤ 2y]. With
    [aₙ ≥ 0], [∏ (1 + aₙ) ≤ exp (Σ aₙ)], so the products are bounded by
    [exp] of the sum when it converges. With [0 ≤ aₙ < 1] and [Σ aₙ]
    convergent, the products [∏ (1 - aₙ)] converge to a positive limit:
    from the index where [aₙ ≤ 1/2] the logarithms of the factors are
    summable, and the products are the exponentials of their sums.
    Example: the first bound at [0].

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
    2. Products of [1 + aₙ]
    3. Products of [1 - aₙ]
    4. Examples

    Layer: Analysis.

    Provenance: FormalML; module QLearn/Dvoretzky (`xm1_exp`,
    `part_prod_n_le_h`, `part_prod_n_le`, `Rmult_le_mult_1`, `prod_bounded_1`,
    `exp_part_prod`, `exp_part_prod_n`, `Fprod_not_0`, `pos1`,
    `prod_exp_bound`, `Fprod_B`, `Fprod_B2`, lines 197-700 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 4167 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations RangeSum CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln LnDerivative Sequences LimitAlgebra
  LimitOrder Series AbsoluteSeries SquareSums InfiniteProduct ProductLogSum.
Local Open Scope hierarchy_scope.

(** * 1. The exponential below [1 - y] *)

Lemma exp_neg_two_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (h0 : 0 ≤ y) (h1 : y ≤ / 2) : exp (- (2 * y)) ≤ 1 - y.
Proof.
  assert (p : 0 < 1 - y) by linarith.
  pose proof (ln_ineq_lower (1 - y) p) as l.
  assert (e : 1 + 2 * y - / (1 - y) = y * (1 - 2 * y) * / (1 - y)).
  { cfield_paths. exact (Rlt_neq _ p). }
  assert (q : 0 ≤ 1 - 2 * y) by linarith.
  pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ h0 q) (Rlt_le_incl _ _ (Rinv_pos _ p))) as r.
  rewrite <- e in r.
  rewrite <- (exp_ln (1 - y) p). apply exp_le. linarith.
Qed.

Lemma ln_one_minus_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (h0 : 0 ≤ y) (h1 : y ≤ / 2) : Rabs (ln (1 - y)) ≤ 2 * y.
Proof.
  assert (p : 0 < 1 - y) by linarith.
  assert (p1 : 1 - y ≤ 1) by linarith. pose proof (ln_le_0 (1 - y) p p1) as u.
  pose proof (exp_neg_two_le y h0 h1) as v. rewrite <- (exp_ln (1 - y) p) in v.
  pose proof (exp_le_inv _ _ v). apply Rabs_le; linarith.
Qed.

(** * 2. Products of [1 + aₙ] *)

Lemma prod_one_plus_le_exp `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (h0 : forall k, 0 ≤ a k) (n : nat)
  : prod_range (fun k => 1 + a k) n ≤ exp (sum_range a n).
Proof.
  rewrite exp_sum_range.
  refine (prod_range_le _ _ (fun k => _) (fun k => exp_ineq1_le _) n).
  pose proof (h0 k). linarith.
Qed.

Theorem prod_one_plus_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (h0 : forall k, 0 ≤ a k) (l : R)
  (hs : infinite_sum a l) (n : nat)
  : prod_range (fun k => 1 + a k) n ≤ exp l.
Proof. exact (Rle_trans _ _ _ (prod_one_plus_le_exp a h0 n) (exp_le _ _ (sum_range_le_lim a h0 l hs n))). Qed.

(** * 3. Products of [1 - aₙ] *)

Section OneMinus.
  Context (a : nat -> R) (h0 : forall k, 0 ≤ a k) (h1 : forall k, a k < 1) (l : R).

  (** From an index where the terms are at most [1/2], the log sums converge. *)
  Lemma log_sum_tail_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hs : infinite_sum a l) (N : nat) (hN : forall k, a (k + N)%nat ≤ / 2)
    : {s : R & Un_cv (sum_range (fun k => ln (1 - a (k + N)%nat))) s}.
  Proof.
    destruct (sum_cv_compare (fun k => ln (1 - a (k + N)%nat)) (fun k => 2 * a (k + N)%nat)
                (fun k => ln_one_minus_bound _ (h0 _) (hN k)) _
                (infinite_sum_scal 2 _ _ (infinite_sum_tail a l hs N))) as [s c].
    exact (s; Un_cv_unshift_S _ _ c).
  Qed.

  Theorem prod_one_minus_lim_pos `{lem : ExcludedMiddle} `{ua : Univalence} (hs : infinite_sum a l)
    : merely {c : R & prod (0 < c) (Un_cv (prod_range (fun k => 1 - a k)) c)}.
  Proof.
    assert (pa : forall k, 0 < 1 - a k) by (intros k; pose proof (h1 k); linarith).
    refine (Trunc_functor (-1) _ (infinite_sum_cv_0 a l hs (/ 2) (Rinv_pos _ Rlt_0_2))).
    intros [N hN].
    assert (hb : forall k, a (k + N)%nat ≤ / 2).
    { intros k. pose proof (hN (k + N)%nat (leq_add_l N k)) as d. rewrite Rdist_0_r in d.
      exact (Rlt_le_incl _ _ (Rle_lt_trans _ _ _ (Rle_abs _) d)). }
    destruct (log_sum_tail_cv hs N hb) as [s c].
    pose proof (log_sum_lim_prod (fun k => 1 - a (k + N)%nat) (fun k => pa _) s c) as q.
    exists (prod_range (fun k => 1 - a k) N * exp s). split.
    - exact (Rmult_lt_0_compat _ _ (prod_range_pos _ pa N) (exp_pos s)).
    - refine (Un_cv_unshift _ _ N (Un_cv_ext _ _ _ (fun n => (prod_range_split _ n N)^) _)).
      exact (CV_scal _ _ _ q).
  Qed.
End OneMinus.

(** * 4. Examples *)

(** [exp (-2y) ≤ 1 - y] at [y = 0]. *)
Example exp_neg_two_le_zero `{lem : ExcludedMiddle} `{ua : Univalence} : exp (- (2 * 0)) ≤ 1 - 0 :=
  exp_neg_two_le 0 (Rle_refl 0) (Rlt_le_incl _ _ (Rinv_pos 2 Rlt_0_2)).
