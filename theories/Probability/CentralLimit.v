(** The central limit theorem by Stein's method. Let [X 0, X 1, ...]
    be independent random variables with [E Xₖ = 0], [E Xₖ² = 1] and
    [E |Xₖ|³ ≤ β], and [W = (X 0 + ... + X (n-1)) / √n]. For a bounded
    [h] with a derivative bounded by [H₁], and [c] the expectation of
    [h] under the standard normal law,
    [|E h (W) - c| ≤ 3 (2 (H + |c|) + H₁) (1 + β / 2) / √n]
    ([clt_bound]); so [E h (W)] tends to [c] ([central_limit]).

    The bounded solution [f] of [f' (w) - w f (w) = h (w) - c]
    (SteinSolution) turns [E h (W) - c] into [E [f' (W) - W f (W)]]
    (SteinTransfer's [stein_transfer]), and SteinStep's [stein_step]
    puts [E [W f (W)]] within [|f''| (1 + β / 2) / √n] of [E f' (W)].

    The theorem is proved against test functions with a bounded
    derivative, not every bounded continuous one, so it gives
    [E h (W) → c] for those test functions only.

    Original, following Ross, Fundamentals of Stein's method,
    Probability Surveys 8 (2011), arXiv 1109.1880v1, Theorem 3.2 with
    Lemmas 3.3 and 3.4 (pages 10 and 11), in the third-moment form the
    remark after Theorem 3.2 (page 10) mentions without stating it; the
    variables need not be identically distributed. Theorem 3.2 bounds
    the Wasserstein distance, a supremum over every [h] with
    [|h'| ≤ 1], by [Σ E |Xᵢ|³ / n^{3/2} + √2 √(Σ E Xᵢ⁴) / (√π n)];
    [clt_bound] instead bounds [|E h (W) - c|] for each [h] separately,
    needs [h] bounded, has a constant depending on [H] and [|c|] and
    other constants, and so bounds no Wasserstein distance; in place of
    Ross's Theorem 3.1 it uses SteinTransfer's identity for the one
    [h]. The normalised sum and Stein's
    step are in SteinStep since fix S6-21 (2026-10-23).

    Contents:
    1. The bound
    2. The limit

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist Archimedean.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Analysis Require Import Sequences Derivatives Sqrt LimitAlgebra LimitOrder
  SeriesThresholds.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  VarianceSum Density NormalDensity SteinSolution SteinTransfer SteinStep.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section CentralLimit.

  (** * 1. The bound *)

  Theorem clt_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f) (beta : R)
      (hint1 : forall k, IsIntegrable (pmeasure P) (f k))
      (hint2 : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (hint3 : forall k, IsIntegrable (pmeasure P) (fun x => Rabs (f k x) * (f k x * f k x)))
      (hmean : forall k, expectation P (f k) = 0)
      (hvar : forall k, expectation P (fun x => f k x * f k x) = 1)
      (hbeta : forall k, expectation P (fun x => Rabs (f k x) * (f k x * f k x)) ≤ beta)
      (h h' : R -> R) (hd : forall x, derivable_pt_lim h x (h' x))
    (Hb Hd : R) (hb : forall x, Rabs (h x) ≤ Hb) (hb1 : forall x, Rabs (h' x) ≤ Hd)
    (c : R) (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c) (n : nat) (hn : (0 < n)%nat)
    : Rabs (expectation P (fun x => h (normalized_sum f n x)) - c)
      ≤ 3 * (2 * (Hb + Rabs c) + Hd) * (1 + beta / 2) / sqrt (INR n).
  Proof.
    pose proof (measurable_normalized f hm n).
    pose proof (integrable_scal (pmeasure P) (/ sqrt (INR n)) _
                  (IsIntegrable0 := integrable_sum_range P f hint1 n)) as i.
    pose proof (transport (IsIntegrable (pmeasure P))
                  (path_forall _ (normalized_sum f n) (fun x => Rmult_comm _ _)) i).
    exact (stein_transfer P (normalized_sum f n) h h' hd Hb Hd hb hb1 c hN _
             (fun g g1 g2 d0 d1 b0 b1 b2 => stein_step P f hm hi beta hint1 hint2 hint3 hmean
                                              hvar hbeta g g1 g2 _ _ _ d0 d1 b0 b1 b2 n hn)).
  Qed.

  (** * 2. The limit *)

  (** So [E h (W)] tends to [c]. *)
  Corollary central_limit `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f) (beta : R)
      (hint1 : forall k, IsIntegrable (pmeasure P) (f k))
      (hint2 : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (hint3 : forall k, IsIntegrable (pmeasure P) (fun x => Rabs (f k x) * (f k x * f k x)))
      (hmean : forall k, expectation P (f k) = 0)
      (hvar : forall k, expectation P (fun x => f k x * f k x) = 1)
      (hbeta : forall k, expectation P (fun x => Rabs (f k x) * (f k x * f k x)) ≤ beta)
      (h h' : R -> R) (hd : forall x, derivable_pt_lim h x (h' x))
    (Hb Hd : R) (hb : forall x, Rabs (h x) ≤ Hb) (hb1 : forall x, Rabs (h' x) ≤ Hd)
    (c : R) (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c)
    : Un_cv (fun m => expectation P (fun x => h (normalized_sum f (S m) x))) c.
  Proof.
    set (K := 3 * (2 * (Hb + Rabs c) + Hd) * (1 + beta / 2)).
    assert (inv0 : forall m, 0 ≤ / INR (S m))
      by (intro m; exact (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos m)))).
    pose proof (CV_scal K _ 0 (sqrt_lim_0 _ inv0 Un_cv_inv_INR)) as hv.
    assert (z : K * 0 = 0) by cring_paths. rewrite z in hv. cbv beta in hv.
    assert (hn : forall m, (0 < S m)%nat) by (intro m; exact _).
    assert (bd : forall m, Rabs (expectation P (fun x => h (normalized_sum f (S m) x)) - c)
                           ≤ K * sqrt (/ INR (S m))).
    { intro m. refine (Rle_trans _ _ _ (clt_bound P f hm hi beta hint1 hint2 hint3 hmean hvar hbeta h h' hd Hb Hd hb hb1 c hN (S m) (hn m)) _).
      pose proof (INR_S_pos m) as p. pose proof (sqrt_lt_pos _ p) as q.
      pose proof (sqrt_sqrt _ (Rlt_le_incl _ _ p)) as r.
      set (t := sqrt (INR (S m))) in *.
      assert (e : sqrt (/ INR (S m)) = / t).
      { apply sqrt_unique; [exact (Rlt_le_incl _ _ (Rinv_pos _ q)) |].
        assert (w : / t * / t = / (t * t)) by (cfield_paths; apply Rlt_neq; exact q).
        rewrite r in w. exact w. }
      rewrite e. apply Rle_refl. }
    intros eps he. refine (Trunc_functor (-1) _ (hv eps he)). intros [N hN']. exists N.
    intros m lm. pose proof (hN' m lm) as q. unfold Rdist in q |- *.
    assert (e0 : K * sqrt (/ INR (S m)) - 0 = K * sqrt (/ INR (S m))) by cring_paths.
    rewrite e0 in q. pose proof (bd m) as b.
    pose proof (Rabs_pos (expectation P (fun x => h (normalized_sum f (S m) x)) - c)).
    rewrite (Rabs_pos_eq (K * _)) in q by linarith. linarith.
  Qed.

End CentralLimit.
