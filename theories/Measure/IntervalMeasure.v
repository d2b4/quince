(** Lebesgue measure on an interval [[a, b)], as the measure with density
    the indicator of [[a, b)]: every set has finite measure, a
    subinterval [[y, x)] of [[a, b)] has measure [x - y], the integral of
    a function continuous on [R] is its Riemann integral over [[a, b]],
    and two such functions lie in its [L²] with inner product the Riemann
    integral of their product.

    Written here, following the use of [L²(0, 1)] in J. K. Hunter, Notes
    on Partial Differential Equations (UC Davis, revised 2014-06-18),
    Example 4.8, p. 97, which integrates over [(0, 1)]; the measure here
    is on [[a, b)], which differs from [(a, b)] by the null point [a].
    The construction is [Fourier/CircleMeasure]'s, for any [a], [b].

    Contents:
    1. The measure
    2. Continuous functions
    3. Examples

    Layer: Measure.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Integral.
From Quince.Measure Require Import MeasurableMap.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import MeasurableReal.
From Quince.Measure Require Import ExtendedReal.
From Quince.Measure Require Import ExtendedSeries.
From Quince.Measure Require Import Measure.
From Quince.Measure Require Import Integral.
From Quince.Measure Require Import Integrable.
From Quince.Measure Require Import IntegralAdditive.
From Quince.Measure Require Import IndicatorReal.
From Quince.Measure Require Import LebesgueBorel.
From Quince.Measure Require Import LebesgueIntervals.
From Quince.Measure Require Import LebesgueRiemann.
From Quince.Measure Require Import LebesgueContinuous.
From Quince.Measure Require Import WithDensity.
From Quince.Measure Require Import LpIntegrable.
From Quince.Measure Require Import L2Inner.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section IntervalMeasure.

  Context `{HasTrChoice 0 nat} (a b : R).

  (** * 1. The measure *)

  Global Instance measurable_rind_interval `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap (rind (ico a b))
    := measurable_rind (ico a b) (measurable_ico _ _).

  Definition interval_measure `{lem : ExcludedMiddle} `{ua : Univalence}
      : (R -> HProp) -> ennreal
    := with_density lebesgue (rind (ico a b)).

  Global Instance ismeasure_interval `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasure interval_measure
    := ismeasure_with_density lebesgue (rind (ico a b)).

  (** Every set has finite measure, at most the length of [[a, b)]. *)
  Lemma interval_measure_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      (U : R -> HProp) : interval_measure U <> infty.
  Proof.
    refine (finite_le _ (lebesgue (ico a b)) _ (lebesgue_ico_finite _ _)).
    rewrite <- (lintegral_rind lebesgue (ico a b) (measurable_ico _ _)).
    apply lintegral_mono. intros x. apply of_real_le.
    pose proof (Rmult_le_compat_l _ _ _ (rind_nonneg (ico a b) x) (rind_le_one U x)) as l.
    exact (transport (fun t => _ ≤ t) (Rmult_1_r _) l).
  Qed.

  (** The measure of [[y, x)] is at most its length. *)
  Lemma interval_measure_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (y x : R) (p : y ≤ x) : interval_measure (ico y x) ≤ of_real (x - y).
  Proof.
    rewrite <- (lebesgue_ico y x p).
    rewrite <- (lintegral_rind lebesgue (ico y x) (measurable_ico _ _)).
    apply lintegral_mono. intros t. apply of_real_le.
    pose proof (Rmult_le_compat_r _ _ _ (rind_nonneg (ico y x) t) (rind_le_one (ico a b) t)) as l.
    exact (transport (fun s => _ ≤ s) (Rmult_1_l _) l).
  Qed.

  (** On a subinterval of [[a, b)] it is the length. *)
  Lemma interval_measure_ico `{lem : ExcludedMiddle} `{ua : Univalence}
      (y x : R) (ay : a ≤ y) (p : y ≤ x) (xb : x ≤ b)
    : interval_measure (ico y x) = of_real (x - y).
  Proof.
    rewrite <- (lebesgue_ico y x p).
    rewrite <- (lintegral_rind lebesgue (ico y x) (measurable_ico _ _)).
    apply lintegral_ext. intros t. apply ap.
    rewrite (rind_meet (ico a b) (ico y x) t).
    apply rind_ext.
    - intros q. exact (snd q).
    - intros [l u]. exact ((Rle_trans _ _ _ ay l, Rlt_le_trans _ _ _ u xb), (l, u)).
  Qed.

  Lemma integral_interval `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) `{!IsMeasurableMap g}
    : integral interval_measure g = integral lebesgue (piece g a b).
  Proof.
    refine (integral_with_density lebesgue (rind (ico a b)) (rind_nonneg (ico a b)) g @ _).
    apply integral_ext. intros x. unfold piece. exact (Rmult_comm _ _).
  Qed.

  (** * 2. Continuous functions *)

  Lemma integrable_interval_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (hf : forall x, continuity_pt f x)
    : IsIntegrable interval_measure f.
  Proof.
    pose proof (measurable_of_continuity_pt f hf).
    pose proof (integrable_piece f (locally_bounded_continuous f hf) a b) as i.
    refine (integrable_with_density lebesgue (rind (ico a b)) (rind_nonneg (ico a b)) f
              (IsIntegrable0 := _)).
    refine (transport (IsIntegrable lebesgue) (path_forall _ _ _) i).
    intros x. unfold piece. exact (Rmult_comm _ _).
  Qed.

  Lemma integral_interval_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (hf : forall x, continuity_pt f x) (pr : Riemann_integrable f a b)
    : integral interval_measure f = RiemannInt f a b pr.
  Proof.
    pose proof (measurable_of_continuity_pt f hf).
    rewrite (integral_interval f).
    exact (lebesgue_riemann f (locally_bounded_continuous f hf) a b pr)^.
  Qed.

  Lemma islp_interval_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) (hc : forall x, continuity_pt h x)
    : IsLp interval_measure 2 h.
  Proof.
    pose proof (measurable_of_continuity_pt h hc) as mh.
    apply (islp_two_of_square interval_measure); [exact mh |].
    exact (integrable_interval_continuous (fun x => h x * h x)
             (fun x => continuity_pt_mult _ _ x (hc x) (hc x))).
  Qed.

  (** The [L²] inner product of two continuous functions is the Riemann
      integral of their product. *)
  Theorem l2_interval_riemann `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : R -> R) (hf : forall x, continuity_pt f x) (hg : forall x, continuity_pt g x)
    (pr : Riemann_integrable (fun x => f x * g x) a b)
    : l2_inner interval_measure f g = RiemannInt (fun x => f x * g x) a b pr.
  Proof.
    exact (integral_interval_continuous (fun x => f x * g x)
             (fun x => continuity_pt_mult _ _ x (hf x) (hg x)) pr).
  Qed.

End IntervalMeasure.

(** * 3. Examples *)

Example interval_measure_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (a b : R) (U : R -> HProp)
  : interval_measure a b U = with_density lebesgue (rind (ico a b)) U
  := idpath.

(** The unit interval has measure [1]. *)
Example interval_measure_unit `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat}
  : interval_measure 0 1 (ico 0 1) = of_real 1.
Proof.
  refine (interval_measure_ico 0 1 0 1 (Rle_refl _) (Rlt_le_incl _ _ Rlt_0_1) (Rle_refl _) @ _).
  apply ap. cring_paths.
Qed.
