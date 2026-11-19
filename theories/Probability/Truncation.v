(** Truncations of a non-negative integrable random variable, for the
    strong law of large numbers with a finite mean. [truncate t y] is [y]
    below [t] and [0] from [t] on. For [h ≥ 0] integrable:
    - [Σ_{k < N} P(h ≥ k + 1) ≤ E h], as at most [y] of the numbers
      [1, 2, ...] are at most [y];
    - [Σ_{m < M} E (truncate (m + 1) h)² / (m + 1)² ≤ 2 E h], from the
      pointwise bound [Σ_{m : y < m + 1} y² / (m + 1)² ≤ 2 y], a
      telescoping bound over an up-closed set (GeometricIndices) with
      [bₘ = 2 y² / (m + 1)];
    - [E (truncate (n + 1) h) → E h], by dominated convergence.

    Original; Durrett, *Probability: Theory and Examples*, 5th edition
    (version of January 11, 2019), section 2.4, for the statements,
    for one [h ≥ 0] where Durrett truncates each [Xₖ] at [|Xₖ| ≤ k]
    and here [h < k] is kept. The first is the bound in the proof of
    Lemma 2.4.2 (p. 76), with [P(h ≥ k + 1)] for [P(|Xₖ| > k)]. The
    second is Lemma 2.4.3 (p. 76) with [E Yₖ²] for [var (Yₖ)] and [2]
    for [4], through the pointwise bound, which is Lemma 2.4.4
    (p. 76) multiplied by [y / 2]. The third is the dominated
    convergence step of the proof of Theorem 2.4.1 (p. 77).

    Contents:
    1. Truncating a real
    2. Truncating a random variable

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Archimedean Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences SquareSums GeometricIndices.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear IndicatorReal DominatedConvergence.
From Quince.Probability Require Import ProbabilityMeasure Independence
  LebesgueExpectation MarkovIntegral VarianceSum.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
Section Truncation.


  (** * 1. Truncating a real *)

  Definition truncate `{lem : ExcludedMiddle} (t y : R) : R := y * rind (level_lt idmap t) y.

  Example truncate_at `{lem : ExcludedMiddle}
      (t y : R) : truncate t y = y * rind (level_lt idmap t) y := idpath.

  Lemma truncate_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      (t y : R) (h : y < t) : truncate t y = y.
  Proof.
    unfold truncate. rewrite (rind_in _ y h). cring_paths.
  Qed.

  Lemma truncate_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      (t y : R) (h : t ≤ y) : truncate t y = 0.
  Proof.
    unfold truncate. rewrite (rind_out _ y (fun l => Rlt_not_le _ _ l h)). cring_paths.
  Qed.

  Lemma measurable_truncate `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : IsMeasurableMap (truncate t).
  Proof.
    exact (@measurable_real_mult _ _ R _ _ idmap (rind (level_lt idmap t)) _
             (measurable_rind _ (measurable_real_lt idmap t))).
  Qed.

  Lemma truncate_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (t y : R) : Rabs (truncate t y) ≤ Rabs y.
  Proof.
    destruct (Rle_lt_dec t y) as [l | l].
    - rewrite (truncate_ge t y l), Rabs_R0. exact (Rabs_pos y).
    - rewrite (truncate_lt t y l). exact (Rle_refl _).
  Qed.

  Lemma truncate_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (t y : R) (hy : 0 ≤ y) : 0 ≤ truncate t y.
  Proof.
    destruct (Rle_lt_dec t y) as [l | l].
    - rewrite (truncate_ge t y l). exact (Rle_refl 0).
    - rewrite (truncate_lt t y l). exact hy.
  Qed.

  Lemma truncate_le_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (t y : R) (pt : 0 ≤ t) (hy : 0 ≤ y) : truncate t y ≤ t.
  Proof.
    destruct (Rle_lt_dec t y) as [l | l].
    - rewrite (truncate_ge t y l). exact pt.
    - rewrite (truncate_lt t y l). exact (Rlt_le_incl _ _ l).
  Qed.

  (** At most [y] of the numbers [1, 2, ...] are at most [y]. *)
  Lemma count_below `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) (hy : 0 ≤ y) (N : nat)
    : sum_range (fun k => rind (ge_event idmap (INR (S k))) y) N ≤ y.
  Proof.
    induction N as [| N IH].
    - exact hy.
    - change (sum_range (fun k => rind (ge_event idmap (INR (S k))) y) N
              + rind (ge_event idmap (INR (S N))) y ≤ y).
      destruct (Rle_lt_dec (INR (S N)) y) as [l | l].
      + rewrite (rind_in _ y l).
        pose proof (sum_range_le_const _ 1
                      (fun k => rind_le_one (ge_event idmap (INR (S k))) y) N) as c.
        change (INR (S N)) with (1 + INR N) in l.
        assert (z : INR N * 1 = INR N) by cring_paths. rewrite z in c. linarith.
      + rewrite (rind_out _ y (fun q => Rlt_not_le _ _ l q)).
        assert (z : forall a : R, a + 0 = a) by (intro; cring_paths). rewrite z. exact IH.
  Qed.

  Lemma truncate_square_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (hy : 0 ≤ y) (M : nat)
    : sum_range (fun m => truncate (INR (S m)) y * truncate (INR (S m)) y
                          * / (INR (S m) * INR (S m))) M
      ≤ 2 * y.
  Proof.
    (* telescoping over [{m : y < m + 1}] with [bₘ = 2 y² / (m + 1)] *)
    refine (upset_telescope (fun m => y < INR (S m))
              (fun m => match Rle_lt_dec (INR (S m)) y with
                        | inl l => inr (fun q => Rlt_not_le _ _ q l)
                        | inr q => inl q end) _ _
              (fun m => 2 * (y * y) * / INR (S m)) _ _ _ _ _ _ M).
    - intros m q. change (INR (S (S m))) with (1 + INR (S m)). pose proof Rlt_0_1. linarith.
    - intros m nq. destruct (Rle_lt_dec (INR (S m)) y) as [l | l]; [| destruct (nq l)].
      rewrite (truncate_ge _ y l). cring_paths.
    - (* [y²/a² ≤ 2y²/a - 2y²/(a + 1)], the difference being [y² (a - 1)/(a² (a + 1))] *)
      intros m q. rewrite (truncate_lt _ y q).
      change (INR (S (S m))) with (1 + INR (S m)).
      pose proof (INR_S_pos m) as pa. set (a := INR (S m)) in *.
      assert (a1 : 1 ≤ a)
        by (unfold a; change (1 ≤ 1 + INR m); pose proof (INR_nonneg m); linarith).
      pose proof (Rle_0_sqr y) as py. set (Y := y * y) in *.
      assert (e : 2 * Y * / a - 2 * Y * / (1 + a) - Y * / (a * a)
                  = Y * (a - 1) * / (a * a * (1 + a))).
      { cfield_paths.
        split; refine (Rlt_neq _ _); [exact pa | change (0 < 1 + a); linarith]. }
      assert (qq : 0 ≤ Y * (a - 1) * / (a * a * (1 + a))).
      { refine (Rmult_le_pos _ _ (Rmult_le_pos _ _ py _) (Rlt_le_incl _ _ (Rinv_pos _ _)));
          [linarith |].
        refine (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ pa pa) _). linarith. }
      rewrite <- e in qq. generalize dependent (Y * / (a * a)). generalize (2 * Y * / a).
      generalize (2 * Y * / (1 + a)). intros u v w _ qq. linarith.
    - intro m. pose proof (INR_S_pos m) as pa.
      refine (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pa))).
      pose proof (Rle_0_sqr y). linarith.
    - linarith.
    - (* [2y²/a ≤ 2y] for [y < a] *)
      intros m q. pose proof (INR_S_pos m) as pa. set (a := INR (S m)) in *.
      assert (e : 2 * (y * y) * / a = 2 * y * (y * / a)) by cring_paths. rewrite e.
      assert (b : y * / a ≤ 1).
      { assert (one : a * / a = 1) by (cfield_paths; exact (Rlt_neq _ pa)).
        rewrite <- one.
        exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pa)) (Rlt_le_incl _ _ q)). }
      assert (p2y : 0 ≤ 2 * y) by linarith.
      pose proof (Rmult_le_compat_l _ _ _ p2y b) as c.
      assert (z : 2 * y * 1 = 2 * y) by cring_paths. rewrite z in c. exact c.
  Qed.

  (** * 2. Truncating a random variable *)

  Lemma tail_prob_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (h : X -> R) `{!IsMeasurableMap h} `{!IsIntegrable (pmeasure P) h}
    (h0 : forall x, 0 ≤ h x) (N : nat)
    : sum_range (fun k => P (ge_event h (INR (S k)))) N ≤ expectation P h.
  Proof.
    pose proof (fun k => measurable_ge_event h (INR (S k))) as mA.
    pose proof (fun k => integrable_prind P _ (mA k)) as hi.
    assert (e : sum_range (fun k => P (ge_event h (INR (S k)))) N
                = expectation P (fun x => sum_range (fun k => rind (ge_event h (INR (S k))) x) N)).
    { rewrite (expectation_sum_range P (fun k => rind (ge_event h (INR (S k)))) hi N).
      apply (ap (fun g => sum_range g N)). apply path_forall. intro k.
      exact (expectation_rind P _ (mA k))^. }
    rewrite e. pose proof (integrable_sum_range P _ hi N).
    refine (expectation_mono P _ _ _). intro x.
    exact (count_below (h x) (h0 x) N).
  Qed.

  Lemma truncated_square_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (h : X -> R) `{!IsMeasurableMap h} `{!IsIntegrable (pmeasure P) h}
    (h0 : forall x, 0 ≤ h x) (M : nat)
    : sum_range (fun m => expectation P (fun x => truncate (INR (S m)) (h x)
                                                  * truncate (INR (S m)) (h x))
                          * / (INR (S m) * INR (S m))) M
      ≤ 2 * expectation P h.
  Proof.
    assert (mt : forall t, IsMeasurableMap (fun x => truncate t (h x))).
    { intro t. exact (measurable_compose h (truncate t) (IsMeasurableMap1 := measurable_truncate t)). }
    set (g := fun m x => truncate (INR (S m)) (h x) * truncate (INR (S m)) (h x)
                         * / (INR (S m) * INR (S m))).
    (* each term is bounded, by [(m + 1)² / (m + 1)²] *)
    assert (ig : forall m, IsIntegrable (pmeasure P) (g m)).
    { intro m. pose proof (mt (INR (S m))).
      refine (integrable_bounded P (g m) (INR (S m) * INR (S m) * / (INR (S m) * INR (S m))) _).
      intro x. unfold g. pose proof (INR_S_pos m) as pa.
      pose proof (truncate_nonneg (INR (S m)) (h x) (h0 x)) as tn.
      pose proof (truncate_le_bound (INR (S m)) (h x) (Rlt_le_incl _ _ pa) (h0 x)) as tb.
      set (T := truncate (INR (S m)) (h x)) in *.
      pose proof (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ pa pa))) as pc.
      rewrite Rabs_pos_eq.
      - refine (Rmult_le_compat_r _ _ _ pc _).
        exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ tn tb)
                 (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pa) tb)).
      - exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ tn tn) pc). }
    assert (e : forall m, expectation P (fun x => truncate (INR (S m)) (h x)
                                                  * truncate (INR (S m)) (h x))
                          * / (INR (S m) * INR (S m)) = expectation P (g m)).
    { intro m. pose proof (mt (INR (S m))). unfold g.
      assert (pf : (fun x => truncate (INR (S m)) (h x) * truncate (INR (S m)) (h x)
                             * / (INR (S m) * INR (S m)))
                   = (fun x => / (INR (S m) * INR (S m))
                               * (truncate (INR (S m)) (h x) * truncate (INR (S m)) (h x))))
        by (apply path_forall; intro x; cring_paths).
      rewrite pf.
      rewrite (expectation_scal P _ (fun x => truncate (INR (S m)) (h x)
                                             * truncate (INR (S m)) (h x))).
      cring_paths. }
    (* the sum of expectations is the expectation of the sum, at most [E (2 h)] *)
    rewrite (ap (fun w => sum_range w M) (path_forall _ _ e)).
    rewrite <- (expectation_sum_range P g ig M).
    pose proof (integrable_sum_range P g ig M).
    rewrite <- (expectation_scal P 2 h).
    refine (expectation_mono P _ _ _). intro x.
    exact (truncate_square_sum (h x) (h0 x) M).
  Qed.

  Theorem truncated_mean_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (h : X -> R) `{!IsMeasurableMap h} `{!IsIntegrable (pmeasure P) h}
    (h0 : forall x, 0 ≤ h x)
    : Un_cv (fun n => expectation P (fun x => truncate (INR (S n)) (h x))) (expectation P h).
  Proof.
    assert (mt : forall t, IsMeasurableMap (fun x => truncate t (h x))).
    { intro t. exact (measurable_compose h (truncate t) (IsMeasurableMap1 := measurable_truncate t)). }
    refine (dominated_convergence (pmeasure P) (fun n x => truncate (INR (S n)) (h x))
              (fun n => mt _) h _ h _).
    - (* the truncations equal [h x] once [n + 1 > h x] *)
      intros x eps pe. pose proof (archimedes (h x)) as w. strip_truncations.
      destruct w as [N hN]. apply tr. exists N. intros n hn.
      assert (l : h x < INR (S n))
        by exact (Rlt_le_trans _ _ _ hN (INR_le _ _ (leq_trans hn (leq_succ_r (leq_refl n))))).
      unfold Rdist. cbv beta. rewrite (truncate_lt _ _ l).
      assert (z : h x - h x = 0) by cring_paths. rewrite z, Rabs_R0. exact pe.
    - intros n x. refine (Rle_trans _ _ _ (truncate_abs_le _ _) _).
      rewrite (Rabs_pos_eq _ (h0 x)). exact (Rle_refl _).
  Qed.

End Truncation.
