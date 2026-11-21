(** Windows of length [2π] on the circle. For a function of period [2π] that is only integrable,
    any such window gives the same integral ([integral_circle_window]), by a split of the interval
    at a period. The integral sees no change at a point ([circle_integral_away]).

    Original over [Fourier/CircleMeasure] and [Fourier/Periodic]. No text is followed.

    Contents:
    1. Intervals
    2. Windows of length 2π
    3. Change at a point
    4. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity TrigSeries Pi.
From Quince.Measure Require Import MeasurableMap SigmaAlgebra Borel ExtendedReal ExtendedArith
  Integrable IntegralLinear MeasurableReal IndicatorReal IntegrableSets LebesgueIntervals
  LebesgueBorel WithDensity AlmostEverywhere IntegralAE IntegralTranslate.
From Quince.Fourier Require Import CircleMeasure Periodic.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section CircleWindow.

  (** * 1. Intervals *)

  Lemma rind_ico_in `{lem : ExcludedMiddle} `{ua : Univalence}
      (a c t : R) (l : a ≤ t) (u : t < c) : rind (ico a c) t = 1.
  Proof. exact (rind_in _ _ (l, u)). Qed.

  Lemma rind_ico_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      (a c t : R) (h : t < a) : rind (ico a c) t = 0.
  Proof. apply rind_out. intros [l _]. exact (Rlt_not_le _ _ h l). Qed.

  Lemma rind_ico_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      (a c t : R) (h : c ≤ t) : rind (ico a c) t = 0.
  Proof. apply rind_out. intros [_ u]. exact (Rlt_not_le _ _ u h). Qed.

  Definition ae_ne_point `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (u : R) : ae lebesgue (fun t => t <> u)
    := Build_ae lebesgue (point u) (measurable_point u) (lebesgue_point u) (fun _ n e => n e).

  (** * 2. Windows of length 2π *)

  (** [[a, a + 2π)] is [[a, π)] and a translate of [[-π, a)]. *)
  Lemma window_split `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hp : periodic g) (a : R) (l : - pi ≤ a) (u : a ≤ pi) (t : R)
    : g t * rind (ico a (a + 2 * pi)) t
      = g t * rind circle_set t * rind (ico a pi) t
        + g (t - 2 * pi) * rind circle_set (t - 2 * pi) * rind (ico (- pi) a) (t - 2 * pi).
  Proof.
    pose proof pi_pos as pp.
    unfold circle_set.
    destruct (Rle_lt_dec a t) as [t1 | t1].
    - destruct (Rle_lt_dec pi t) as [t2 | t2].
      + destruct (Rle_lt_dec (a + 2 * pi) t) as [t3 | t3].
        * rewrite (rind_ico_ge a _ t t3), (rind_ico_ge a pi t t2),
            (rind_ico_ge (- pi) a (t - 2 * pi) ltac:(linarith)). cring_paths.
        * assert (ep : g (t - 2 * pi) = g t).
          { assert (e : t = (t - 2 * pi) + 2 * pi) by cring_paths.
            exact ((hp _)^ @ ap g e^). }
          rewrite (rind_ico_in a _ t t1 t3), (rind_ico_ge a pi t t2),
            (rind_ico_in (- pi) pi (t - 2 * pi) ltac:(linarith) ltac:(linarith)),
            (rind_ico_in (- pi) a (t - 2 * pi) ltac:(linarith) ltac:(linarith)), ep.
          cring_paths.
      + rewrite (rind_ico_in a (a + 2 * pi) t t1 ltac:(linarith)), (rind_ico_in a pi t t1 t2),
          (rind_ico_lt (- pi) pi (t - 2 * pi) ltac:(linarith)),
          (rind_ico_in (- pi) pi t ltac:(linarith) t2). cring_paths.
    - rewrite (rind_ico_lt a _ t t1), (rind_ico_lt a pi t t1),
        (rind_ico_lt (- pi) pi (t - 2 * pi) ltac:(linarith)). cring_paths.
  Qed.

  Lemma circle_split `{lem : ExcludedMiddle} `{ua : Univalence}
      (G : R -> R) (hG : forall t, rind circle_set t = 0 -> G t = 0) (a t : R)
    (l : - pi ≤ a) (u : a ≤ pi)
    : G t = G t * rind (ico a pi) t + G t * rind (ico (- pi) a) t.
  Proof.
    destruct (Rle_lt_dec a t) as [t1 | t1].
    - destruct (Rle_lt_dec pi t) as [t2 | t2].
      + rewrite (hG t (rind_ico_ge (- pi) pi t t2)). cring_paths.
      + rewrite (rind_ico_in a pi t t1 t2), (rind_ico_ge (- pi) a t t1). cring_paths.
    - destruct (Rle_lt_dec (- pi) t) as [t0 | t0].
      + rewrite (rind_ico_lt a pi t t1), (rind_ico_in (- pi) a t t0 t1). cring_paths.
      + rewrite (hG t (rind_ico_lt (- pi) pi t t0)). cring_paths.
  Qed.

  Local Lemma circle_part_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (t : R) (h : rind circle_set t = 0)
    : g t * rind circle_set t = 0.
  Proof. rewrite h. cring_paths. Qed.

  Lemma integrable_circle_window `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (g : R -> R) `{!IsIntegrable circle_measure g} (hp : periodic g)
    (a : R) (l : - pi ≤ a) (u : a ≤ pi)
    : IsIntegrable lebesgue (fun t => g t * rind (ico a (a + 2 * pi)) t).
  Proof.
    pose proof (integrable_of_with_density lebesgue (rind circle_set) (rind_nonneg circle_set) g)
      as iG.
    pose (G := fun t => g t * rind circle_set t).
    pose proof (integrable_mult_rind lebesgue G (ico a pi) (measurable_ico _ _)) as i1.
    pose proof (integrable_mult_rind lebesgue G (ico (- pi) a) (measurable_ico _ _)) as i2.
    pose proof (integrable_translate (2 * pi) (fun t => G t * rind (ico (- pi) a) t)) as i3.
    rewrite (path_forall _ _ (window_split g hp a l u)).
    exact (integrable_plus lebesgue (fun t => G t * rind (ico a pi) t)
             (fun t => G (t - 2 * pi) * rind (ico (- pi) a) (t - 2 * pi))).
  Qed.

  Lemma integral_circle_window `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (g : R -> R) `{!IsIntegrable circle_measure g} (hp : periodic g)
    (a : R) (l : - pi ≤ a) (u : a ≤ pi)
    : integral lebesgue (fun t => g t * rind (ico a (a + 2 * pi)) t)
      = integral circle_measure g.
  Proof.
    pose proof (integrable_of_with_density lebesgue (rind circle_set) (rind_nonneg circle_set) g)
      as iG.
    pose (G := fun t => g t * rind circle_set t).
    pose proof (integrable_mult_rind lebesgue G (ico a pi) (measurable_ico _ _)) as i1.
    pose proof (integrable_mult_rind lebesgue G (ico (- pi) a) (measurable_ico _ _)) as i2.
    pose (G1 := fun t => G t * rind (ico a pi) t).
    pose (G2 := fun t => G t * rind (ico (- pi) a) t).
    pose proof (integrable_translate (2 * pi) G2) as i3.
    assert (eG : G = fun t => G1 t + G2 t).
    { apply path_forall. intros t.
      exact (circle_split G (fun t h => circle_part_zero g t h) a t l u). }
    rewrite (path_forall _ _ (window_split g hp a l u)).
    refine ((integral_plus lebesgue G1 (fun t => G2 (t - 2 * pi))) @ _).
    rewrite (integral_translate (2 * pi) G2).
    refine ((integral_plus lebesgue G1 G2)^ @ (ap (integral lebesgue) eG)^ @ _).
    exact (integral_with_density lebesgue (rind circle_set) (rind_nonneg circle_set) g)^.
  Qed.

  (** * 3. Change at a point *)

  (** The circle holds one point where [sin (t / 2)] vanishes, and it is null. *)
  Lemma circle_integral_away `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (F G : R -> R) `{!IsMeasurableMap F} `{!IsMeasurableMap G}
    (h : forall t, t <> 0 -> - pi ≤ t -> t < pi -> F t = G t)
    : integral circle_measure F = integral circle_measure G.
  Proof.
    refine (integral_with_density lebesgue (rind circle_set) (rind_nonneg circle_set) F @ _
            @ (integral_with_density lebesgue (rind circle_set) (rind_nonneg circle_set) G)^).
    refine (integral_ae_eq lebesgue _ _ (ae_mono lebesgue _ _ _ (ae_ne_point 0))).
    intros t n. unfold circle_set.
    destruct (Rle_lt_dec (- pi) t) as [l | l].
    - destruct (Rle_lt_dec pi t) as [u | u].
      + rewrite (rind_ico_ge (- pi) pi t u). cring_paths.
      + rewrite (h t n l u). reflexivity.
    - rewrite (rind_ico_lt (- pi) pi t l). cring_paths.
  Qed.

End CircleWindow.

(** * 4. Examples *)

Section Examples.

  Example rind_ico_at_lo `{lem : ExcludedMiddle} `{ua : Univalence} : rind (ico 0 1) 0 = 1.
  Proof. exact (rind_ico_in 0 1 0 (Rle_refl _) Rlt_0_1). Qed.

End Examples.
