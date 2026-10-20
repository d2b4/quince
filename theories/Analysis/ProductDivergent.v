(** Products of [1 - aₙ] for a divergent sum. A real sequence diverges
    to [+∞] ([cv_infty]) when it is eventually above every real, and a
    divergent sum scaled by a positive constant diverges (original). If
    [0 ≤ aₙ ≤ 1] and the partial sums of [aₙ] diverge to [+∞], then the
    products of the [1 - aₙ] tend to zero: each factor is at most
    [exp (- aₙ)], so the product is at most [exp] of minus the partial
    sum. The terms of a convergent series of squares tend to zero.
    Example: the partial sums of the constant sequence 1 diverge.

    Re-proved from FormalML QLearn/infprod ([l1_divergent],
    [a1_pos_pf], [Fprod_0], [sum_inf_prod_0_lt1], [sum_inf_prod_0],
    [series_sq_finite_lim_0]; lines 691-722 and 959-1108; Koundinya
    Vajjha, Avraham Shinnar, Barry Trager, Vasily Pestun, Nathan Fulton;
    IBM's FormalML project).
    Changes: divergence to [+∞] is [cv_infty], eventually above every
    real, rather than Coquelicot's limit in [Rbar]; the products bounded
    by [exp] of minus the partial sums directly, by [1 + x ≤ exp x],
    rather than through their logarithms; one statement for
    [0 ≤ aₙ ≤ 1], upstream's case [aₙ < 1] being an instance; a term
    smaller than [ε] from its square smaller than [ε²] by factoring,
    with no square root.

    Contents:
    1. Divergence to infinity
    2. Products tending to zero
    3. Series of squares
    4. Examples

    Layer: Analysis.
    Dependencies: InfiniteProduct, Exp, ExpDerivative, Sequences, Series;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities, Abs,
    AbsTriangle, Dist, Archimedean; Hierarchy Operations, Notations,
    Ring, RangeSum, OrderedRing; HoTT Basics, Types, Truncations, Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Ring RangeSum OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Dist
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp ExpDerivative Sequences Series InfiniteProduct.
Local Open Scope hierarchy_scope.

#[local] Instance issemiring_R : IsSemiRing R := issemiring_isring.

(** * 1. Divergence to infinity *)

Definition cv_infty (u : nat -> R) : Type
  := forall M : R, merely {N : nat & forall n, (N <= n)%nat -> M < u n}.

(** Scaling by a positive constant keeps a divergent sum divergent. *)
Lemma cv_infty_sum_scal (u : nat -> R) (m : R) (hm : 0 < m) (h : cv_infty (sum_range u))
  : cv_infty (sum_range (fun t => u t * m)).
Proof.
  intros M. pose proof (h (M / m)) as hN. strip_truncations. destruct hN as [N hN].
  refine (tr (N; fun k hk => _)). rewrite <- (sum_range_mult_r m u k).
  pose proof (Rmult_lt_compat_r _ _ _ hm (hN k hk)) as b.
  assert (e : M / m * m = M) by (field_paths; exact (Rlt_Req_neq' _ hm)).
  rewrite e in b. exact b.
Qed.

(** * 2. Products tending to zero *)

Lemma one_minus_le_exp (x : R) : 1 - x ≤ exp (- x).
Proof. pose proof (exp_sub_lin_nonneg (- x)). linarith. Qed.

Lemma prod_one_minus_le_exp (a : nat -> R) (h1 : forall k, a k ≤ 1) (n : nat)
  : prod_range (fun k => 1 - a k) n ≤ exp (- sum_range a n).
Proof.
  induction n as [| n IH].
  - change (1 ≤ exp (- 0)). assert (e : - 0 = 0) by ring_paths. rewrite e, exp_0.
    exact (Rle_refl _).
  - rewrite prod_range_S. change (sum_range a (S n)) with (sum_range a n + a n).
    assert (e : - (sum_range a n + a n) = - sum_range a n + - a n) by ring_paths.
    rewrite e, exp_plus.
    refine (Rmult_le_compat_nonneg _ _ _ _ _ _ IH (one_minus_le_exp (a n))).
    + apply prod_range_nonneg. intros k. pose proof (h1 k). linarith.
    + pose proof (h1 n). linarith.
Qed.

(** [exp (- s)] is below [ε] once [s] is above [/ ε]. *)
Lemma exp_opp_small (s e : R) (he : 0 < e) (hs : / e < s) : exp (- s) < e.
Proof.
  rewrite exp_Ropp. pose proof (exp_sub_lin_nonneg s).
  pose proof (Rinv_pos e he) as hie.
  assert (l : / e < exp s) by linarith.
  rewrite <- (Rinv_involutive_pos e he). exact (Rinv_lt_contravar _ _ hie l).
Qed.

Theorem prod_one_minus_lim_0 (a : nat -> R) (h0 : forall k, 0 ≤ a k) (h1 : forall k, a k ≤ 1)
  (d : cv_infty (sum_range a))
  : Un_cv (prod_range (fun k => 1 - a k)) 0.
Proof.
  intros e he. refine (Trunc_functor (-1) _ (d (/ e))). intros [N hN]. exists N.
  intros n hn. rewrite Rdist_0_r, Rabs_pos_eq.
  - exact (Rle_lt_trans _ _ _ (prod_one_minus_le_exp a h1 n) (exp_opp_small _ _ he (hN n hn))).
  - apply prod_range_nonneg. intros k. pose proof (h1 k). linarith.
Qed.

(** * 3. Series of squares *)

Lemma abs_lt_of_sqr_lt (x e : R) (he : 0 < e) (h : x * x < e * e) : Rabs x < e.
Proof.
  pose proof (Rabs_pos x) as p. assert (q : 0 < Rabs x + e) by linarith.
  assert (s : Rabs x * Rabs x = x * x)
    by (rewrite <- Rabs_mult; exact (Rabs_pos_eq _ (Rle_0_sqr x))).
  assert (n : (Rabs x - e) * (Rabs x + e) < 0).
  { assert (r : (Rabs x - e) * (Rabs x + e) = x * x - e * e) by (rewrite <- s; ring_paths).
    rewrite r. linarith. }
  pose proof (Rmult_lt_compat_r _ _ _ (Rinv_pos _ q) n) as m.
  assert (r : (Rabs x - e) * (Rabs x + e) * / (Rabs x + e) = Rabs x - e).
  { rewrite <- Rmult_assoc, (Rinv_l _ (Rlt_neq _ q)). ring_paths. }
  rewrite r in m. assert (z : 0 * / (Rabs x + e) = 0) by ring_paths. rewrite z in m. linarith.
Qed.

Theorem series_sqr_lim_0 (a : nat -> R) (l : R) (s : infinite_sum (fun k => a k * a k) l)
  : Un_cv a 0.
Proof.
  intros e he. pose proof (infinite_sum_cv_0 _ _ s (e * e) (Rmult_lt_0_compat _ _ he he)) as m.
  refine (Trunc_functor (-1) _ m). intros [N hN]. exists N. intros n hn.
  rewrite Rdist_0_r. apply (abs_lt_of_sqr_lt _ _ he).
  pose proof (hN n hn) as k. rewrite Rdist_0_r in k.
  exact (Rle_lt_trans _ _ _ (Rle_abs _) k).
Qed.

(** * 4. Examples *)

Lemma sum_range_ones (n : nat) : sum_range (fun _ => 1) n = INR n.
Proof.
  induction n as [| n IH]; [reflexivity |].
  change (sum_range (fun _ => 1) n + 1 = 1 + INR n). rewrite IH. ring_paths.
Qed.

Example cv_infty_sum_ones : cv_infty (sum_range (fun _ => 1)).
Proof.
  intros M. refine (Trunc_functor (-1) _ (archimedes M)). intros [N hN]. exists N.
  intros n hn. rewrite sum_range_ones. exact (Rlt_le_trans _ _ _ hN (INR_le N n hn)).
Qed.
