(** Slutsky's theorem. If [f n] converges in distribution to [f0] and
    [g n] converges in probability to a constant [c], then
    [f n + g n] converges in distribution to [f0 + c] ([slutsky_plus])
    and [f n g n] to [f0 c] ([slutsky_mult]). A sequence converging in
    distribution is tight: for every [eps > 0] there is a bound [M] that
    [|f n|] exceeds with probability below [eps] for all large [n]
    ([tight_of_converges_in_distribution]); only the limit's law enters,
    so the bound holds whenever the laws of [f n] converge weakly
    ([tight_of_weak_conv]).

    [f n + c] and [f n c] converge in distribution by the continuous
    mapping theorem (WeakConvergence), and each is close in probability
    to the sequence of the theorem (ConvergenceInProbability): the first
    differs from [f n + g n] by [|g n - c|], the second from [f n g n]
    by [|f n| |g n - c|], which tightness keeps small.

    Original; Mathlib [MeasureTheory/Function/ConvergenceInDistribution]
    at 56a0058 ([TendstoInDistribution.prodMk_of_tendstoInMeasure_const],
    Slutsky's theorem for the pair, and its continuous images) for the
    statement; here for real random variables, with the limit [f0] on
    the same space as the [f n] (Mathlib's limit may live on another
    space), and only its images under addition (Mathlib's
    [TendstoInDistribution.add_of_tendstoInMeasure_const]) and
    multiplication, proved here by closeness in probability; the joint
    convergence of the pair and its other continuous images are not
    proved.

    Contents:
    1. Tightness
    2. The sum
    3. The product
    4. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders
 HPropLattice CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity MonotoneContinuity.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasureMonotone FiniteMeasure
  MeasurableReal Integrable.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable DistributionFunction
  WeakConvergence WeakDistribution WeakConverse ConvergenceInProbability.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Slutsky.

  (** * 1. Tightness *)

  Lemma measurable_abs_gt `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (a : X -> R) (ma : IsMeasurableMap a) (M : R)
    : is_measurable (level_gt (fun x => Rabs (a x)) M).
  Proof. exact (measurable_real_gt _ (IsMeasurableMap0 := measurable_real_abs a) M). Qed.

  (** [|a| > M] puts [a] below [u1] or above [u2] when [- M ≤ u1] and [u2 ≤ M]. *)
  Lemma prob_abs_gt_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (a : X -> R) (ma : IsMeasurableMap a) (M u1 u2 : R)
    (h1 : - M ≤ u1) (h2 : u2 ≤ M)
    : P (level_gt (fun x => Rabs (a x)) M)
      ≤ P (fun x => Build_HProp (a x ≤ u1)) + (1 - P (fun x => Build_HProp (a x ≤ u2))).
  Proof.
    pose proof (measurable_real_le a u1) as m1. pose proof (measurable_real_le a u2) as m2.
    pose proof (measurable_compl _ m2) as m2c.
    rewrite <- (prob_compl P _ m2).
    refine (Rle_trans _ _ _ (measure_mono P _ _ (measurable_abs_gt a ma M)
              (measurable_join _ _ m1 m2c) _) (prob_join_le P _ _ m1 m2c)).
    intros x hx. change (M < Rabs (a x)) in hx. destruct (Rle_lt_dec (a x) u2) as [l | l].
    - apply tr, inl. change (a x ≤ u1). destruct (Rle_lt_dec (a x) u1) as [l' | l'].
      + exact l'.
      + assert (q1 : - M ≤ a x) by linarith. assert (q2 : a x ≤ M) by linarith.
        destruct (Rlt_not_le _ _ hx (Rabs_le _ _ q1 q2)).
    - apply tr, inr. intros l'. exact (Rlt_not_le _ _ l l').
  Qed.

  (** Tightness needs the limit only as a law [Q0] on the reals. *)
  Theorem tight_of_weak_conv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : nat -> X -> R) `{forall n, IsMeasurableMap (f n)}
    (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
    (w : weak_conv (fun n => law P (f n)) Q0) (eps : R) (he : 0 < eps)
    : merely {M : R & prod (0 < M)
        {N : nat & forall n, (N <= n)%nat -> P (level_gt (fun x => Rabs (f n x)) M) < eps}}.
  Proof.
    assert (pe4 : 0 < eps / 2 / 2) by linarith.
    (* Continuity points [u1] and [u2] beyond the two tails of the limit. *)
    refine (Trunc_rec _ (left_tail Q0 _ pe4)). intros [lo [hlo0 hlo]].
    refine (Trunc_rec _ (right_tail Q0 _ pe4)). intros [hi [hhi0 hhi]].
    destruct (monotone_continuity_point _ (distribution_mono Q0) (lo - 1) lo
                ltac:(linarith)) as [u1 [[a1 b1] c1]].
    destruct (monotone_continuity_point _ (distribution_mono Q0) hi (hi + 1)
                ltac:(linarith)) as [u2 [[a2 b2] c2]].
    pose proof (distribution_mono Q0 _ _ (Rlt_le_incl _ _ b1)).
    pose proof (distribution_mono Q0 _ _ (Rlt_le_incl _ _ a2)).
    refine (Trunc_rec _ (weak_conv_distribution _ Q0 w u1 c1 _ pe4)). intros [M1 k1].
    refine (Trunc_rec _ (weak_conv_distribution _ Q0 w u2 c2 _ pe4)). intros [M2 k2].
    pose proof (Rmax_l (- u1) u2) as m1. pose proof (Rmax_r (- u1) u2) as m2.
    assert (pM : 0 < Rmax (- u1) u2) by linarith.
    refine (tr (Rmax (- u1) u2; (pM, (nat_max M1 M2; fun n hn => _)))).
    destruct (Rdist_lt_bounds _ _ _ (k1 n (leq_trans (leq_nat_max_l M1 M2) hn))) as [_ e1].
    destruct (Rdist_lt_bounds _ _ _ (k2 n (leq_trans (leq_nat_max_r M1 M2) hn))) as [e2 _].
    change (distribution_function (law P (f n)) u1)
      with (P (fun x => Build_HProp (f n x ≤ u1))) in e1.
    change (distribution_function (law P (f n)) u2)
      with (P (fun x => Build_HProp (f n x ≤ u2))) in e2.
    assert (q : - Rmax (- u1) u2 ≤ u1) by linarith.
    pose proof (prob_abs_gt_le P (f n) _ (Rmax (- u1) u2) u1 u2 q m2).
    linarith.
  Qed.

  Corollary tight_of_converges_in_distribution `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
    `{forall n, IsMeasurableMap (f n)} (f0 : X -> R) `{!IsMeasurableMap f0}
    (w : converges_in_distribution P f f0) (eps : R) (he : 0 < eps)
    : merely {M : R & prod (0 < M)
        {N : nat & forall n, (N <= n)%nat -> P (level_gt (fun x => Rabs (f n x)) M) < eps}}.
  Proof. exact (tight_of_weak_conv P f (law P f0) w eps he). Qed.

  (** * 2. The sum *)

  Theorem slutsky_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f g : nat -> X -> R) `{forall n, IsMeasurableMap (f n)}
    `{forall n, IsMeasurableMap (g n)} (f0 : X -> R) `{!IsMeasurableMap f0} (c : R)
    (w : converges_in_distribution P f f0) (pg : converges_in_probability P g (fun _ => c))
    : converges_in_distribution P (fun n x => f n x + g n x) (fun x => f0 x + c).
  Proof.
    pose proof (fun y => continuity_pt_plus _ _ y (continuity_pt_id y) (continuity_pt_const c y))
      as cc.
    pose proof (continuous_mapping_rv P f f0 (fun y => y + c) cc w) as w'.
    pose proof (fun n => measurable_real_plus (f n) (fun _ => c)
                           (IsMeasurableMap1 := measurable_real_const c)).
    pose proof (fun n => measurable_real_plus (f n) (g n)).
    pose proof (measurable_real_plus f0 (fun _ => c) (IsMeasurableMap1 := measurable_real_const c)).
    refine (converges_in_distribution_of_close P (fun n x => f n x + c) _ _ w' _).
    refine (close_in_probability_le P _ _ g (fun _ _ => c) _ pg).
    intros n x. unfold Rdist.
    assert (e : f n x + c - (f n x + g n x) = - (g n x - c)) by cring_paths.
    rewrite e, Rabs_Ropp. exact (Rle_refl _).
  Qed.

  (** * 3. The product *)

  (** [|a c - a b| > eta] needs [|a| > M] or [|b - c| > eta / M]. *)
  Lemma prob_mult_far `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (a b : X -> R) (ma : IsMeasurableMap a) (mb : IsMeasurableMap b)
    (c M eta : R) (pM : 0 < M)
    : P (level_gt (fun x => Rdist (a x * c) (a x * b x)) eta)
      ≤ P (level_gt (fun x => Rabs (a x)) M) + P (level_gt (fun x => Rdist (b x) c) (eta / M)).
  Proof.
    pose proof (measurable_real_const (X := X) c) as mc.
    pose proof (measurable_far _ _ (measurable_real_mult a (fun _ => c))
                  (measurable_real_mult a b) eta) as m0.
    pose proof (measurable_abs_gt a ma M) as mA.
    pose proof (measurable_far b (fun _ => c) mb mc (eta / M)) as mB.
    refine (Rle_trans _ _ _ (measure_mono P _ _ m0 (measurable_join _ _ mA mB) _)
              (prob_join_le P _ _ mA mB)).
    intros x hx. change (eta < Rdist (a x * c) (a x * b x)) in hx. rewrite Rdist_mult_l in hx.
    destruct (Rle_lt_dec (Rabs (a x)) M) as [l | l].
    2: exact (tr (inl l)).
    apply tr, inr. change (eta / M < Rdist (b x) c).
    destruct (Rle_lt_dec (Rdist (b x) c) (eta / M)) as [l' | l'].
    2: exact l'.
    destruct (Rlt_not_le _ _ hx). rewrite Rdist_sym.
    pose proof (Rmult_le_compat_r _ _ _ (Rdist_pos (b x) c) l).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pM) l').
    assert (e : M * (eta / M) = eta) by (cfield_paths; exact (Rlt_neq _ pM)).
    rewrite e in X1. linarith.
  Qed.

  Theorem slutsky_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f g : nat -> X -> R) `{forall n, IsMeasurableMap (f n)}
    `{forall n, IsMeasurableMap (g n)} (f0 : X -> R) `{!IsMeasurableMap f0} (c : R)
    (w : converges_in_distribution P f f0) (pg : converges_in_probability P g (fun _ => c))
    : converges_in_distribution P (fun n x => f n x * g n x) (fun x => f0 x * c).
  Proof.
    pose proof (fun y => continuity_pt_mult _ _ y (continuity_pt_id y) (continuity_pt_const c y))
      as cc.
    pose proof (continuous_mapping_rv P f f0 (fun y => y * c) cc w) as w'.
    pose proof (fun n => measurable_real_mult (f n) (fun _ => c)
                           (IsMeasurableMap1 := measurable_real_const c)).
    pose proof (fun n => measurable_real_mult (f n) (g n)).
    pose proof (measurable_real_mult f0 (fun _ => c) (IsMeasurableMap1 := measurable_real_const c)).
    refine (converges_in_distribution_of_close P (fun n x => f n x * c) _ _ w' _).
    intros eta he eps pe.
    assert (pe2 : 0 < eps / 2) by linarith.
    refine (Trunc_rec _ (tight_of_converges_in_distribution P f f0 w _ pe2)).
    intros [M [pM [N0 k0]]].
    refine (Trunc_rec _ (pg (eta / M) (Rdiv_pos _ _ he pM) _ pe2)). intros [N1 k1].
    refine (tr (nat_max N0 N1; fun n hn => _)).
    pose proof (k0 n (leq_trans (leq_nat_max_l N0 N1) hn)).
    destruct (Rdist_lt_bounds _ _ _ (k1 n (leq_trans (leq_nat_max_r N0 N1) hn))) as [_ e1].
    pose proof (prob_mult_far P (f n) (g n) _ _ c M eta pM).
    pose proof (measure_nonneg (mu := P) _ (measurable_far _ _ (measurable_real_mult (f n) (fun _ => c)
                  (IsMeasurableMap1 := measurable_real_const c)) (measurable_real_mult (f n) (g n)) eta)).
    apply Rdist_lt_of_bounds; linarith.
  Qed.

End Slutsky.

(** * 4. Examples *)

(** Multipliers tending to one in probability keep the limit, as in a
    studentised statistic whose variance estimate is consistent. *)
Example slutsky_mult_one `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{IsSigmaAlgebra X}
  (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (f g : nat -> X -> R)
  `{forall n, IsMeasurableMap (f n)} `{forall n, IsMeasurableMap (g n)}
  (f0 : X -> R) `{!IsMeasurableMap f0}
  (w : converges_in_distribution P f f0) (pg : converges_in_probability P g (fun _ => 1))
  : converges_in_distribution P (fun n x => f n x * g n x) (fun x => f0 x * 1)
  := slutsky_mult P f g f0 1 w pg.
