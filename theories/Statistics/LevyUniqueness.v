(** Lévy's uniqueness theorem: two laws on [R] with the same
    characteristic function have the same distribution function
    ([levy_uniqueness]). For [x], [h > 0] and [M ≥ 0], the plateau
    [r], [0] up to [-(M + 1)], [1] on [[-M, x]] and [0] from [x + h] on,
    a product of two of [Probability/Ramp]'s ramps ([plateau]), is
    continuous, vanishes outside an interval, and lies
    between [1_{y ≤ x} - 1_{|y| > M}] and [1_{y ≤ x + h}]. With [M]
    from the tails of the first law, [char_fn_eq_compact] gives
    [F₁(x) - ε < E₁ r = E₂ r ≤ F₂(x + h)], so [F₁(x) ≤ F₂(x + h)]
    ([distribution_le_shift]), and the right-continuity of [F₂] gives
    [F₁(x) ≤ F₂(x)].

    Original, following Avigad, Hölzl and Serafin, "A formally verified
    proof of the central limit theorem", arXiv 1405.7012v3, section 4.3,
    p. 30 ([Levy_uniqueness]); they conclude that the two measures are
    equal, and here only their distribution functions are. Their proof
    goes through the inversion theorem, this one through
    [Statistics/CharFnCompact].

    Contents:
    1. The plateau
    2. Uniqueness
    3. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity LimitOrder.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Slutsky
  DistributionFunction Ramp.
From Quince.Statistics Require Import CharacteristicFunction CharFnContinuity CharFnCompact.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The plateau *)

(** [0] up to [-(M + 1)], [1] on [[-M, x]], [0] from [x + h] on, linear
    between: the ramp down from [x] to [x + h] times one minus the ramp
    down from [-(M + 1)] to [-M]. *)
Definition plateau `{lem : ExcludedMiddle} `{ua : Univalence}
    (M x h y : R) : R := ramp x (x + h) y * (1 - ramp (- (M + 1)) (- M) y).

Section Plateau.

  Context (M x h : R) (hh : 0 < h).

  Let hx `{lem : ExcludedMiddle} `{ua : Univalence} : x < x + h := ltac:(linarith).
  Let hM `{lem : ExcludedMiddle} `{ua : Univalence} : - (M + 1) < - M := ltac:(pose proof Rlt_0_1; linarith).

  Lemma plateau_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) : continuity_pt (plateau M x h) y.
  Proof.
    exact (continuity_pt_mult _ _ y (continuity_pt_ramp _ _ y)
             (continuity_pt_minus _ _ y (continuity_pt_const 1 y) (continuity_pt_ramp _ _ y))).
  Qed.

  Lemma plateau_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) : (0 ≤ plateau M x h y) * (plateau M x h y ≤ 1).
  Proof.
    unfold plateau.
    pose proof (ramp_nonneg x (x + h) y) as a0. pose proof (ramp_le_one x (x + h) y) as a1.
    pose proof (ramp_nonneg (- (M + 1)) (- M) y). pose proof (ramp_le_one (- (M + 1)) (- M) y).
    assert (b0 : 0 ≤ 1 - ramp (- (M + 1)) (- M) y) by linarith.
    assert (b1 : 1 - ramp (- (M + 1)) (- M) y ≤ 1) by linarith.
    split; [exact (Rmult_le_pos _ _ a0 b0)|].
    pose proof (Rmult_le_compat_l _ _ _ a0 b1).
    assert (e : ramp x (x + h) y * 1 = ramp x (x + h) y) by cring_paths.
    linarith.
  Qed.

  Lemma plateau_zero_right `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (p : x + h ≤ y) : plateau M x h y = 0.
  Proof. unfold plateau. rewrite (ramp_right x (x + h) hx y p). cring_paths. Qed.

  Lemma plateau_zero_left `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (p : y ≤ - (M + 1)) : plateau M x h y = 0.
  Proof. unfold plateau. rewrite (ramp_left _ _ hM y p). cring_paths. Qed.

  Lemma plateau_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (p : - M ≤ y) (q : y ≤ x) : plateau M x h y = 1.
  Proof.
    unfold plateau. rewrite (ramp_left x (x + h) hx y q), (ramp_right _ _ hM y p). cring_paths.
  Qed.

  (** Vanishing outside [[-L, L]], for [L = |M + 1| + |x + h|]. *)
  Lemma plateau_support `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (p : Rabs (M + 1) + Rabs (x + h) < Rabs y)
    : plateau M x h y = 0.
  Proof.
    pose proof (Rabs_pos (M + 1)). pose proof (Rabs_pos (x + h)).
    pose proof (Rle_abs (M + 1)). pose proof (Rle_abs (x + h)).
    destruct (Rle_lt_dec 0 y) as [l | l].
    - rewrite (Rabs_pos_eq y l) in p. exact (plateau_zero_right y ltac:(linarith)).
    - rewrite (Rabs_left y l) in p. exact (plateau_zero_left y ltac:(linarith)).
  Qed.

End Plateau.

(** * 2. Uniqueness *)

Section Shift.

  Context (Q1 Q2 : (R -> HProp) -> R).

  (** [F₁(x) ≤ F₂(x + h)]: [F₁(x) - ε < E₁ r = E₂ r ≤ F₂(x + h)]. *)
  Lemma distribution_le_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q1}
      `{IsProbabilityMeasure1 : !IsProbabilityMeasure Q2}
      (hphi : forall t, char_fn Q1 t = char_fn Q2 t) (x h : R) (hh : 0 < h)
    : distribution_function Q1 x ≤ distribution_function Q2 (x + h).
  Proof.
    assert (small : forall eps, 0 < eps
                    -> distribution_function Q1 x - distribution_function Q2 (x + h) < eps).
    { intros eps he. refine (Trunc_rec _ (tail_small Q1 eps he)). intros [M [M0 tM]].
      pose proof (plateau_continuous M x h) as cr.
      assert (rb : forall y, Rabs (plateau M x h y) ≤ 1).
      { intro y. destruct (plateau_bounds M x h hh y) as [a b]. apply Rabs_le; linarith. }
      pose proof (char_fn_eq_compact Q1 Q2 hphi (plateau M x h) cr _ (plateau_support M x h hh))
        as e.
      pose proof (borel_continuous_R (plateau M x h) (IsContinuous0 := iscontinuous_of_pt _ cr))
        as mr.
      pose proof (integrable_bounded Q1 (plateau M x h) 1 rb).
      pose proof (integrable_bounded Q2 (plateau M x h) 1 rb).
      set (A := level_gt (fun y : R => Rabs y) M).
      pose proof (measurable_abs_gt idmap _ M : is_measurable A) as mA.
      pose proof (borel_ray_le x : is_measurable (ray_le x)) as mx.
      pose proof (borel_ray_le (x + h) : is_measurable (ray_le (x + h))) as mxh.
      pose proof (integrable_prind Q1 A mA). pose proof (measurable_rind A mA).
      pose proof (integrable_prind Q1 (ray_le x) mx).
      pose proof (integrable_prind Q2 (ray_le (x + h)) mxh).
      assert (ra : forall y, Rabs (rind A y) ≤ 1).
      { intro y. pose proof Rlt_0_1. destruct (LEM (A y) _) as [a | n].
        - rewrite (rind_in A y a). apply Rabs_le; linarith.
        - rewrite (rind_out A y n). apply Rabs_le; linarith. }
      pose proof (integrable_scal_bounded Q1 (- 1) (rind A) ra).
      pose proof (integrable_plus (pmeasure Q1) (rind (ray_le x)) (fun y => - 1 * rind A y)) as i4.
      (* Below: [1_{y ≤ x} - 1_{|y| > M} ≤ plateau M x h y]. *)
      assert (lower : forall y, rind (ray_le x) y + - 1 * rind A y ≤ plateau M x h y).
      { intro y. destruct (plateau_bounds M x h hh y) as [a b]. pose proof Rlt_0_1.
        destruct (LEM (A y) _) as [k | n].
        - rewrite (rind_in A y k).
          assert (i : rind (ray_le x) y ≤ 1).
          { destruct (Rle_lt_dec y x) as [l | l].
            - rewrite (rind_in (ray_le x) y l). apply Rle_refl.
            - rewrite (rind_out (ray_le x) y (fun l' => Rlt_irrefl _ (Rle_lt_trans _ _ _ l' l))).
              linarith. }
          linarith.
        - rewrite (rind_out A y n).
          assert (yM : Rabs y ≤ M).
          { destruct (Rle_lt_dec (Rabs y) M) as [l | l]; [exact l | destruct (n l)]. }
          destruct (Rabs_le_bounds _ _ yM) as [lo _].
          destruct (Rle_lt_dec y x) as [l | l].
          + rewrite (rind_in (ray_le x) y l). rewrite (plateau_one M x h hh y lo l).
            linarith.
          + rewrite (rind_out (ray_le x) y (fun l' => Rlt_irrefl _ (Rle_lt_trans _ _ _ l' l))).
            linarith. }
      (* Above: [plateau M x h y ≤ 1_{y ≤ x + h}]. *)
      assert (upper : forall y, plateau M x h y ≤ rind (ray_le (x + h)) y).
      { intro y. destruct (plateau_bounds M x h hh y) as [a b].
        destruct (Rle_lt_dec y (x + h)) as [l | l].
        - rewrite (rind_in (ray_le (x + h)) y l). exact b.
        - rewrite (rind_out (ray_le (x + h)) y (fun l' => Rlt_irrefl _ (Rle_lt_trans _ _ _ l' l))).
          rewrite (plateau_zero_right M x h hh y (Rlt_le_incl _ _ l)). apply Rle_refl. }
      pose proof (expectation_mono Q1 _ _ lower) as k1.
      pose proof (expectation_mono Q2 _ _ upper) as k2.
      rewrite (expectation_plus Q1 (rind (ray_le x)) (fun y => - 1 * rind A y)),
        expectation_scal, (expectation_rind Q1 (ray_le x) mx), (expectation_rind Q1 A mA) in k1.
      2-3: exact _.
      rewrite (expectation_rind Q2 (ray_le (x + h)) mxh) in k2.
      unfold distribution_function. rewrite e in k1. linarith. }
    pose proof (Rle_0_epsilon _ small). linarith.
  Qed.

End Shift.

(** Lévy's uniqueness theorem: equal characteristic functions give
    equal distribution functions. *)
Theorem levy_uniqueness `{lem : ExcludedMiddle} `{ua : Univalence} (Q1 Q2 : (R -> HProp) -> R)
  `{!IsProbabilityMeasure Q1} `{!IsProbabilityMeasure Q2}
  (hphi : forall t, char_fn Q1 t = char_fn Q2 t) (x : R)
  : distribution_function Q1 x = distribution_function Q2 x.
Proof.
  apply Rle_antisym.
  - exact (Un_cv_ge_const _ _ _ (distribution_right_continuous Q2 x)
             (fun n => distribution_le_shift Q1 Q2 hphi x _ (Rinv_pos _ (INR_S_pos n)))).
  - exact (Un_cv_ge_const _ _ _ (distribution_right_continuous Q1 x)
             (fun n => distribution_le_shift Q2 Q1 (fun t => (hphi t)^) x _
                         (Rinv_pos _ (INR_S_pos n)))).
Qed.

(** * 3. Examples *)

Section Examples.


  Example plateau_at `{lem : ExcludedMiddle} `{ua : Univalence} (M x h y : R)
    : plateau M x h y = ramp x (x + h) y * (1 - ramp (- (M + 1)) (- M) y) := idpath.

  (** The plateau for [M = 0], [x = 0], [h = 1] is [1] at [0] and [0] at [1]. *)
  Example plateau_at_0 `{lem : ExcludedMiddle} `{ua : Univalence} : plateau 0 0 1 0 = 1.
  Proof. apply plateau_one; [exact Rlt_0_1 | rewrite Ropp_0 | ]; apply Rle_refl. Qed.

  Example plateau_at_1 `{lem : ExcludedMiddle} `{ua : Univalence} : plateau 0 0 1 1 = 0.
  Proof.
    apply plateau_zero_right; [exact Rlt_0_1|].
    assert (e : (0 : R) + 1 = 1) by cring_paths. rewrite e. apply Rle_refl.
  Qed.

End Examples.
