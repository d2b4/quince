(** Convergence in probability, and variables close in probability.
    Random variables [f n] and [h n] are close in probability
    ([close_in_probability]) when for every [η > 0] the probability that
    they differ by more than [η] tends to zero; [f n] converges in
    probability to [f0] ([converges_in_probability]) when it is close
    to the constant sequence [f0]. If [f n] converges in distribution to
    [f0] and [h n] is close to [f n] in probability, [h n] converges in
    distribution to [f0] too ([converges_in_distribution_of_close], from
    [weak_conv_of_close], where the limit is any law on the reals); so
    convergence in probability gives convergence in distribution
    ([converges_in_distribution_of_probability]).

    The proof goes through distribution functions (WeakConverse): at a
    continuity point [t] of the limit, two continuity points [u1 < t <
    u2] near [t] (MonotoneContinuity) squeeze [P (h n ≤ t)] between
    [P (f n ≤ u1)] and [P (f n ≤ u2)], up to the probability that [h n]
    and [f n] differ by more than [min (t - u1) (u2 - t)].

    Original; Mathlib [MeasureTheory/Function/ConvergenceInDistribution]
    at 56a0058 ([tendstoInDistribution_of_tendstoInMeasure_sub],
    [TendstoInMeasure.tendstoInDistribution]) for the statements; the
    proof here is by distribution functions.

    Contents:
    1. Closeness in probability
    2. Closeness preserves the limit in distribution
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders
 HPropLattice.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitOrder Continuity MonotoneContinuity.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure MeasureMonotone FiniteMeasure
  MeasurableReal Integrable.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable DistributionFunction
  WeakConvergence WeakDistribution WeakConverse.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Closeness in probability *)

Definition close_in_probability `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Measurable X} (P : (X -> HProp) -> R)
  (f h : nat -> X -> R) : Type
  := forall eta, 0 < eta -> Un_cv (fun n => P (level_gt (fun x => Rdist (f n x) (h n x)) eta)) 0.

Definition converges_in_probability `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Measurable X} (P : (X -> HProp) -> R)
  (f : nat -> X -> R) (f0 : X -> R) : Type
  := close_in_probability P f (fun _ => f0).

Section Close.

  Global Instance measurable_real_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (f h : X -> R) `{!IsMeasurableMap f} `{!IsMeasurableMap h}
    : IsMeasurableMap (fun x => Rdist (f x) (h x)).
  Proof.
    exact (measurable_real_abs (fun x => f x - h x)
             (IsMeasurableMap0 := measurable_real_plus f (fun x => - h x)
                                    (IsMeasurableMap1 := measurable_real_opp h))).
  Qed.

  Lemma measurable_far `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (f h : X -> R) (mf : IsMeasurableMap f) (mh : IsMeasurableMap h) (eta : R)
    : is_measurable (level_gt (fun x => Rdist (f x) (h x)) eta).
  Proof. exact (measurable_real_gt _ eta). Qed.

  (** Closeness passes to pairs that are pointwise nearer. *)
  Lemma close_in_probability_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f h f' h' : nat -> X -> R) `{forall n, IsMeasurableMap (f n)}
    `{forall n, IsMeasurableMap (h n)} `{forall n, IsMeasurableMap (f' n)}
    `{forall n, IsMeasurableMap (h' n)}
    (hle : forall n x, Rdist (f n x) (h n x) ≤ Rdist (f' n x) (h' n x))
    (c : close_in_probability P f' h')
    : close_in_probability P f h.
  Proof.
    intros eta he.
    refine (Un_cv_squeeze _ _ _ 0 (Un_cv_const 0) (c eta he)
              (fun n => measure_nonneg _ (measurable_far _ _ _ _ eta))
              (fun n => measure_mono P _ _ (measurable_far _ _ _ _ eta) (measurable_far _ _ _ _ eta) _)).
    intros x hx. exact (Rlt_le_trans _ _ _ hx (hle n x)).
  Qed.

  (** * 2. Closeness preserves the limit in distribution *)

  (** If [a ≤ t], then [b ≤ u] or [b] is more than [u - t] above [a]. *)
  Lemma prob_le_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (a b : X -> R) (ma : IsMeasurableMap a) (mb : IsMeasurableMap b)
    (t u eta : R) (he : eta ≤ u - t)
    : P (fun x => Build_HProp (a x ≤ t))
      ≤ P (fun x => Build_HProp (b x ≤ u)) + P (level_gt (fun x => Rdist (a x) (b x)) eta).
  Proof.
    pose proof (measurable_real_le a t). pose proof (measurable_real_le b u).
    pose proof (measurable_far a b ma mb eta).
    refine (Rle_trans _ _ _ (measure_mono P _ _ _ (measurable_join _ _ _ _) _) (prob_join_le P _ _ _ _));
      try assumption.
    intros x hx. destruct (Rle_lt_dec (b x) u) as [l | l].
    - exact (tr (inl l)).
    - apply tr, inr. change (eta < Rdist (a x) (b x)). rewrite Rdist_sym.
      pose proof (Rle_abs (b x - a x)). change (a x ≤ t) in hx. unfold Rdist. linarith.
  Qed.


  (** The limit enters only as a law [Q0] on the reals. *)
  Theorem weak_conv_of_close `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f h : nat -> X -> R)
    `{forall n, IsMeasurableMap (f n)} `{forall n, IsMeasurableMap (h n)}
    (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
    (w : weak_conv (fun n => law P (f n)) Q0) (c : close_in_probability P f h)
    : weak_conv (fun n => law P (h n)) Q0.
  Proof.
    refine (distribution_weak_conv _ Q0 _). intros t ct eps he.
    assert (c' : close_in_probability P h f).
    { refine (close_in_probability_le P _ _ f h _ c). intros n x. rewrite Rdist_sym.
      exact (Rle_refl _). }
    assert (pe2 : 0 < eps / 2) by linarith. assert (pe4 : 0 < eps / 2 / 2) by linarith.
    (* Continuity points [u1 < t < u2] where the limit is within [eps / 2]. *)
    refine (Trunc_rec _ (continuity_pt_full _ t ct (eps / 2) pe2)). intros [d [pd hd]].
    destruct (monotone_continuity_point _ (distribution_mono Q0) (t - d) t
                ltac:(linarith)) as [u1 [[a1 b1] c1]].
    destruct (monotone_continuity_point _ (distribution_mono Q0) t (t + d)
                ltac:(linarith)) as [u2 [[a2 b2] c2]].
    assert (q1 : Rdist u1 t < d) by (apply Rdist_lt_of_bounds; linarith).
    assert (q2 : Rdist u2 t < d) by (apply Rdist_lt_of_bounds; linarith).
    destruct (Rdist_lt_bounds _ _ _ (hd u1 q1)) as [l1 r1].
    destruct (Rdist_lt_bounds _ _ _ (hd u2 q2)) as [l2 r2].
    assert (pn : 0 < Rmin (t - u1) (u2 - t)) by (apply Rmin_pos; linarith).
    pose proof (Rmin_l (t - u1) (u2 - t)). pose proof (Rmin_r (t - u1) (u2 - t)).
    set (eta := Rmin (t - u1) (u2 - t)) in *. clearbody eta.
    (* Convergence at [u1] and [u2]; closeness at [eta]. *)
    refine (Trunc_rec _ (weak_conv_distribution _ Q0 w u1 c1 _ pe4)). intros [M1 k1].
    refine (Trunc_rec _ (weak_conv_distribution _ Q0 w u2 c2 _ pe4)). intros [M2 k2].
    refine (Trunc_rec _ (c eta pn _ pe4)). intros [M3 k3].
    refine (Trunc_rec _ (c' eta pn _ pe4)). intros [M4 k4].
    refine (tr (nat_max (nat_max M1 M2) (nat_max M3 M4); fun m hm => _)).
    destruct (Rdist_lt_bounds _ _ _ (k1 m (leq_trans (leq_trans (leq_nat_max_l M1 M2)
      (leq_nat_max_l _ _)) hm))) as [e1 _].
    destruct (Rdist_lt_bounds _ _ _ (k2 m (leq_trans (leq_trans (leq_nat_max_r M1 M2)
      (leq_nat_max_l _ _)) hm))) as [_ e2].
    destruct (Rdist_lt_bounds _ _ _ (k3 m (leq_trans (leq_trans (leq_nat_max_l M3 M4)
      (leq_nat_max_r _ _)) hm))) as [_ e3].
    destruct (Rdist_lt_bounds _ _ _ (k4 m (leq_trans (leq_trans (leq_nat_max_r M3 M4)
      (leq_nat_max_r _ _)) hm))) as [_ e4].
    pose proof (prob_le_shift P (h m) (f m) _ _ t u2 eta ltac:(assumption)) as up.
    pose proof (prob_le_shift P (f m) (h m) _ _ u1 t eta ltac:(assumption)) as down.
    change (distribution_function (law P (h m)) t) with (P (fun x => Build_HProp (h m x ≤ t))).
    change (distribution_function (law P (f m)) u1)
      with (P (fun x => Build_HProp (f m x ≤ u1))) in e1.
    change (distribution_function (law P (f m)) u2)
      with (P (fun x => Build_HProp (f m x ≤ u2))) in e2.
    apply Rdist_lt_of_bounds; linarith.
  Qed.

  Corollary converges_in_distribution_of_close `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f h : nat -> X -> R)
    `{forall n, IsMeasurableMap (f n)} `{forall n, IsMeasurableMap (h n)}
    (f0 : X -> R) `{!IsMeasurableMap f0}
    (w : converges_in_distribution P f f0) (c : close_in_probability P f h)
    : converges_in_distribution P h f0.
  Proof. exact (weak_conv_of_close P f h (law P f0) w c). Qed.

  Corollary converges_in_distribution_of_probability `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
    `{forall n, IsMeasurableMap (f n)} (f0 : X -> R) `{!IsMeasurableMap f0}
    (c : converges_in_probability P f f0)
    : converges_in_distribution P f f0.
  Proof.
    refine (converges_in_distribution_of_close P (fun _ => f0) f f0
              (converges_in_distribution_self P f0) _).
    refine (close_in_probability_le P _ _ f (fun _ => f0) _ c).
    intros n x. rewrite Rdist_sym. exact (Rle_refl _).
  Qed.

End Close.

(** * 3. Examples *)

Example close_in_probability_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : nat -> X -> R) (f0 : X -> R)
  : converges_in_probability P f f0
    = forall eta, 0 < eta
      -> Un_cv (fun n => P (fun x => Build_HProp (eta < Rdist (f n x) (f0 x)))) 0
  := idpath.
