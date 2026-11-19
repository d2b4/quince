(** The harmonic series and its generalisation, the step sizes of
    stochastic approximation. The partial sums of [Σ 1/(k + 1)] are at
    least [ln (n + 1)], so they diverge to [+∞] (without their first
    term they are at most [ln (n + 1)]); so do the partial sums
    of [Σ 1/(b + c (k + 1))] for [b ≥ 0] and [c > 0], which are at least
    [1/(b + c)] times the harmonic ones, and the sums of a sequence
    started at any index once its own sums diverge. The series
    [Σ 1/(b + c (k + 1))²] converges, by comparison with [Σ 1/(k + 1)²]
    ([Analysis/InverseSquares]), and its terms [1/(b + c (k + 1))] tend
    to zero. Example: the first two harmonic terms sum to [3/2].

    Re-proved from FormalML QLearn/infprod (section
    [Generalized_Harmonic_Series]: [inv_bound_gt], [inv_bound_ge],
    [inv_bound_sq_ge], [genharmonic_series_sq0], [genharmonic_series_sq'],
    [genharmonic_sq_lim'], [harmonic_increasing], [harmonic_series],
    [harmonic_series2], [harmonic_series3], [genharmon],
    [genharmonic_series2]; lines 1582-1911 read; Koundinya Vajjha,
    Avraham Shinnar, Barry Trager, Vasily Pestun, Nathan Fulton; IBM's
    FormalML project).
    [ln_succ_lower] and [harmonic_ln_upper], the bound from above
    [Σ_{k<n} 1/(k + 2) ≤ ln (n + 1)], are original, for the summed
    gaps of MDP/BanditRegret, now of MDP/BanditRegretWeight.
    Changes: the harmonic sums bounded below by [ln (n + 1)], from
    [ln x ≤ x - 1], rather than by Cauchy condensation over powers of
    2; divergence as [cv_infty] rather than a limit in [Rbar]; one
    statement for [b ≥ 0], upstream's [b > 0] forms and the scaled
    harmonic series being instances; the shifted sums in both
    orientations, [j + n] and [n + N]; the squared series over [InverseSquares]
    rather than Stdlib's [sum_inv_sqr_bounded]; the terms tending to
    zero by squeezing, not through the series.

    Contents:
    1. The harmonic series
    2. Comparison, scaling and shifting
    3. The generalised harmonic series
    4. Its squares
    5. Examples

    Layer: Analysis.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Ring RangeSum OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Archimedean Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sequences LimitAlgebra LimitOrder Series
  AbsoluteSeries SquareSums InverseSquares InfiniteProduct ProductDivergent.
Local Open Scope hierarchy_scope.

(** * 1. The harmonic series *)

Lemma ln_succ_step `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : ln (INR (S (S n))) - ln (INR (S n)) ≤ / INR (S n).
Proof.
  pose proof (INR_S_pos n) as p. pose proof (INR_S_pos (S n)) as q.
  rewrite <- (ln_div _ _ q p).
  refine (Rle_rewrite_r _ (ln_le_sub1 _ (Rdiv_pos _ _ q p))).
  change (INR (S (S n))) with (1 + INR (S n)).
  cfield_paths. exact (Rlt_neq _ p).
Qed.

Lemma harmonic_ln `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : ln (INR (S n)) ≤ sum_range (fun k => / INR (S k)) n.
Proof.
  induction n as [| n IH].
  - change (ln (1 + 0) ≤ 0). rewrite Rplus_0_r, ln_1. exact (Rle_refl _).
  - change (ln (INR (S (S n))) ≤ sum_range (fun k => / INR (S k)) n + / INR (S n)).
    pose proof (ln_succ_step n). linarith.
Qed.

(** From above: [ln (n + 2) - ln (n + 1) ≥ 1/(n + 2)], from
    [ln x ≤ x - 1] at [(n + 1)/(n + 2)], so the harmonic sums without
    their first term are at most [ln (n + 1)]. *)
Lemma ln_succ_lower `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : / INR (S (S n)) ≤ ln (INR (S (S n))) - ln (INR (S n)).
Proof.
  pose proof (INR_S_pos n) as p. pose proof (INR_S_pos (S n)) as q.
  pose proof (ln_le_sub1 _ (Rdiv_pos _ _ p q)) as h.
  rewrite (ln_div _ _ p q) in h.
  assert (e : INR (S n) / INR (S (S n)) - 1 = - / INR (S (S n))).
  { change (INR (S (S n))) with (1 + INR (S n)) in *.
    cfield_paths. exact (Rlt_neq _ q). }
  rewrite e in h. linarith.
Qed.

Lemma harmonic_ln_upper `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : sum_range (fun k => / INR (S (S k))) n ≤ ln (INR (S n)).
Proof.
  induction n as [| n IH].
  - change (0 ≤ ln (1 + 0)). rewrite Rplus_0_r, ln_1. exact (Rle_refl _).
  - change (sum_range (fun k => / INR (S (S k))) n + / INR (S (S n)) ≤ ln (INR (S (S n)))).
    pose proof (ln_succ_lower n). linarith.
Qed.

Theorem harmonic_series `{lem : ExcludedMiddle} `{ua : Univalence}
    : cv_infty (sum_range (fun k => / INR (S k))).
Proof.
  intros M. refine (Trunc_functor (-1) _ (archimedes (exp M))). intros [N hN]. exists N.
  intros n hn. refine (Rlt_le_trans _ _ _ _ (harmonic_ln n)).
  refine (transport (fun x => x < _) (ln_exp M) (ln_increasing _ _ (exp_pos M) _)).
  pose proof (INR_le N n hn). change (exp M < 1 + INR n). linarith.
Qed.

(** * 2. Comparison, scaling and shifting *)

Lemma cv_infty_le `{ua : Univalence}
    (u v : nat -> R) (h : forall n, u n ≤ v n) : cv_infty u -> cv_infty v.
Proof.
  intros hu M. refine (Trunc_functor (-1) _ (hu M)). intros [N hN]. exists N. intros n hn.
  exact (Rlt_le_trans _ _ _ (hN n hn) (h n)).
Qed.

Lemma cv_infty_scal `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : R) (u : nat -> R) (hc : 0 < c) : cv_infty u -> cv_infty (fun n => c * u n).
Proof.
  intros hu M. refine (Trunc_functor (-1) _ (hu (M / c))). intros [N hN]. exists N. intros n hn.
  refine (transport (fun x => x < _) _ (Rmult_lt_compat_l _ _ _ hc (hN n hn))).
  cfield_paths. exact (Rlt_neq _ hc).
Qed.

(** The sums of [f] started at [j] diverge once those of [f] do. *)
Lemma cv_infty_shift `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) (j : nat)
  : cv_infty (sum_range f) -> cv_infty (sum_range (fun n => f (j + n)%nat)).
Proof.
  intros hu M. refine (Trunc_functor (-1) _ (hu (M + sum_range f j))). intros [N hN]. exists N.
  intros n hn. pose proof (hN (j + n)%nat (leq_trans hn (leq_add_l n j))) as h.
  rewrite sum_range_add in h. linarith.
Qed.

(** So do those of [f (n + N)], the same tail indexed on the right. *)
Lemma cv_infty_shift_r `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) (N : nat)
  : cv_infty (sum_range f) -> cv_infty (sum_range (fun n => f (n + N)%nat)).
Proof.
  intros hu M. refine (Trunc_functor (-1) _ (hu (M + sum_range f N))). intros [K hK]. exists K.
  intros n hn. pose proof (hK (n + N)%nat (leq_trans hn (leq_add_r n N))) as h.
  rewrite sum_range_add_tail in h. linarith.
Qed.

(** * 3. The generalised harmonic series *)

Section General.

  Lemma genharmonic_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      (b c : R) (hb : 0 ≤ b) (hc : 0 < c)
      (k : nat) : / (b + c) * / INR (S k) ≤ / (b + c * INR (S k)).
  Proof.
    pose proof (INR_S_pos k) as p. pose proof (INR_nonneg k) as p0.
    assert (q1 : 1 ≤ INR (S k)) by (change (1 ≤ 1 + INR k); linarith).
    pose proof (Rmult_le_compat_l _ _ _ hb q1) as q. rewrite Rmult_1_r in q.
    pose proof (Rmult_lt_0_compat _ _ hc p) as r.
    assert (hbc : 0 < b + c) by linarith.
    refine (Rle_rewrite_l _ (Rinv_le_contravar _ ((b + c) * INR (S k)) _ _)).
    - cfield_paths. split; refine (Rlt_neq _ _); assumption.
    - linarith.
    - rewrite Rmult_plus_distr_r. linarith.
  Qed.

  Theorem genharmonic_series `{lem : ExcludedMiddle} `{ua : Univalence}
      (b c : R) (hb : 0 ≤ b) (hc : 0 < c) : cv_infty (sum_range (fun k => / (b + c * INR (S k)))).
  Proof.
    assert (hbc : 0 < b + c) by linarith.
    refine (cv_infty_le _ _ (fun n => _) (cv_infty_scal _ _ (Rinv_pos _ hbc) harmonic_series)).
    rewrite sum_range_mult_l. exact (sum_range_le _ _ n (fun k _ => (genharmonic_lower b c hb hc) k)).
  Qed.

  (** * 4. Its squares *)

  Lemma genharmonic_upper `{lem : ExcludedMiddle} `{ua : Univalence}
      (b c : R) (hb : 0 ≤ b) (hc : 0 < c) (k : nat) : / (b + c * INR (S k)) ≤ / c * / INR (S k).
  Proof.
    pose proof (INR_S_pos k) as p. pose proof (Rmult_lt_0_compat _ _ hc p) as r.
    refine (Rle_rewrite_r _ (Rinv_le_contravar _ _ r (_ : c * INR (S k) ≤ _))).
    - cfield_paths. split; refine (Rlt_neq _ _); assumption.
    - linarith.
  Qed.

  Theorem genharmonic_sqr_series `{lem : ExcludedMiddle} `{ua : Univalence}
      (b c : R) (hb : 0 ≤ b) (hc : 0 < c)
    : {l : R & infinite_sum (fun k => / ((b + c * INR (S k)) * (b + c * INR (S k)))) l}.
  Proof.
    destruct inverse_squares_summable as [s hs].
    refine (sum_cv_compare _ (fun k => / (c * c) * / (INR (S k) * INR (S k))) (fun k => _) _
              (infinite_sum_scal _ _ _ hs)).
    pose proof (INR_S_pos k) as p. pose proof (Rmult_lt_0_compat _ _ hc p) as r.
    assert (y0 : c * INR (S k) ≤ b + c * INR (S k)) by linarith.
    pose proof (Rmult_lt_0_compat _ _ r r) as rr.
    pose proof (Rlt_le_trans _ _ _ rr (mult_le_both _ _ _ _ (Rlt_le_incl _ _ r)
                                         (Rlt_le_incl _ _ r) y0 y0)) as yy.
    rewrite Rabs_pos_eq by exact (Rlt_le_incl _ _ (Rinv_pos _ yy)).
    refine (Rle_rewrite_r _ (Rinv_le_contravar _ _ rr (mult_le_both _ _ _ _
              (Rlt_le_incl _ _ r) (Rlt_le_incl _ _ r) y0 y0))).
    cfield_paths. split; refine (Rlt_neq _ _); assumption.
  Qed.

  Theorem genharmonic_sqr_lim_0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (b c : R) (hb : 0 ≤ b) (hc : 0 < c)
    : Un_cv (fun k => / ((b + c * INR (S k)) * (b + c * INR (S k)))) 0.
  Proof. exact (infinite_sum_cv_0 _ _ (genharmonic_sqr_series b c hb hc).2). Qed.

  Theorem genharmonic_lim_0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (b c : R) (hb : 0 ≤ b) (hc : 0 < c) : Un_cv (fun k => / (b + c * INR (S k))) 0.
  Proof.
    assert (e : / c * 0 = 0) by cring_paths.
    refine (Un_cv_squeeze (fun _ => 0) _ _ 0 (Un_cv_const 0)
              (transport (Un_cv _) e (CV_scal (/ c) _ _ Un_cv_inv_INR)) (fun k => _) (genharmonic_upper b c hb hc)).
    pose proof (Rmult_lt_0_compat _ _ hc (INR_S_pos k)).
    refine (Rlt_le_incl _ _ (Rinv_pos _ _)). linarith.
  Qed.
End General.

(** * 5. Examples *)

Example harmonic_two `{lem : ExcludedMiddle} `{ua : Univalence}
    : sum_range (fun k => / INR (S k)) 2 = 1 + / 2.
Proof.
  change (0 + / (1 + 0) + / (1 + (1 + 0)) = 1 + / 2).
  cfield_paths. pose proof Rlt_0_1. repeat split; apply Rlt_neq; linarith.
Qed.

Example genharmonic_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (b c : R) : sum_range (fun k => / (b + c * INR (S k))) 1 = / (b + c * 1).
Proof. change (0 + / (b + c * (1 + 0)) = / (b + c * 1)). rewrite Rplus_0_r. cring_paths. Qed.
