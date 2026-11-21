(** Reflection on the circle for a function of period [2π] that is only integrable: the
    substitution [t ↦ x - t] keeps the integrable functions ([integrable_circle_reflect]) and the
    integral ([integral_circle_reflect]).

    Original over [Fourier/CircleWindow]. The substitution [t ↦ x - t]
    is the step of J. Lebl, Basic Analysis II, version 6.3, proof of Theorem 11.8.10, pp. 202-203,
    read in the PDF's text and on the rendered p. 202, where it is done for Riemann integrals.

    Contents:
    1. Reflection
    2. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity TrigSeries TrigDerivative Pi.
From Quince.Measure Require Import MeasurableMap SigmaAlgebra Borel ExtendedReal ExtendedArith
  ChangeOfVariables Integrable MeasurableReal IndicatorReal LebesgueIntervals LebesgueBorel
  WithDensity AlmostEverywhere IntegralAE IntegralTranslate IntegralDilate.
From Quince.Fourier Require Import TrigIntegrals CircleMeasure Periodic CircleWindow.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section CircleReflect.

  (** * 1. Reflection *)

  Global Instance measurable_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) `{!IsMeasurableMap g} (x : R)
    : IsMeasurableMap (fun t => g (x - t)).
  Proof.
    assert (m : IsMeasurableMap (fun t => x - t)).
    { apply measurable_of_continuity_pt. intros t.
      exact (continuity_pt_minus _ _ t (continuity_pt_const _ t) (continuity_pt_id t)). }
    exact (measurable_compose (fun t => x - t) g).
  Qed.

  (** The window of [g (x - t)] is [[x - π, x + π)] but for its two ends, which are null. *)
  Lemma reflect_window_ae `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (g : R -> R) (y : R)
    : ae_eq lebesgue
        (fun t => g (0 - (t - y)) * rind (ico (y - pi) (y - pi + 2 * pi)) (0 - (t - y)))
        (fun t => g (y - t) * rind circle_set t).
  Proof.
    pose proof pi_pos as pp.
    refine (ae_mono lebesgue _ _ _ (ae_and lebesgue _ _ (ae_ne_point (- pi)) (ae_ne_point pi))).
    intros t [n1 n2].
    assert (e : 0 - (t - y) = y - t) by cring_paths.
    rewrite e. apply ap. unfold circle_set.
    destruct (Rle_lt_dec (- pi) t) as [t1 | t1].
    - destruct (Rle_lt_dec t (- pi)) as [c | c]; [destruct (n1 (Rle_antisym _ _ c t1)) |].
      destruct (Rle_lt_dec t pi) as [t2 | t2].
      + destruct (Rle_lt_dec pi t) as [d | d]; [destruct (n2 (Rle_antisym _ _ t2 d)) |].
        rewrite (rind_ico_in (- pi) pi t t1 d).
        apply rind_ico_in; linarith.
      + rewrite (rind_ico_ge (- pi) pi t ltac:(linarith)). apply rind_ico_lt. linarith.
    - rewrite (rind_ico_lt (- pi) pi t t1). apply rind_ico_ge. linarith.
  Qed.

  (** Any centre is one in [[0, 2π]], up to a multiple of the period. *)
  Lemma reflect_reduce `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hp : periodic g) (x : R)
    : {y : R & prod (prod (- pi ≤ y - pi) (y - pi ≤ pi)) ((fun t => g (x - t)) = fun t => g (y - t))}.
  Proof.
    destruct (period_reduce (x - pi)) as [s [[l u] r]].
    assert (ea : x - pi + s = x + s - pi) by cring_paths.
    rewrite ea in l, u.
    refine (x + s; ((l, u), _)).
    apply path_forall. intros t.
    assert (e : x + s - t = x - t + s) by cring_paths.
    rewrite e. exact (r g hp _)^.
  Qed.

  Local Lemma minus_one_neq `{lem : ExcludedMiddle} `{ua : Univalence} : (-1 : R) <> 0.
  Proof.
    intros e. apply R1_neq_R0. rewrite <- (Ropp_involutive 1), e. cring_paths.
  Qed.

  (** [integrable_dilate] at [-1], without its scale. *)
  Lemma epushforward_neg `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    : epushforward (fun x => -1 * x) lebesgue = lebesgue.
  Proof.
    refine (epushforward_dilate (-1) minus_one_neq @ _).
    apply path_forall. intros V.
    assert (e : Rabs (/ -1) = 1).
    { rewrite (Rabs_inv (-1) minus_one_neq), Rabs_Ropp, Rabs_R1.
      assert (u : / (1 : R) = / 1 * 1) by cring_paths.
      exact (u @ Rinv_l_left 1 R1_neq_R0). }
    assert (f : fin (Rabs (/ -1)) (Rabs_pos _) = 1).
    { exact (ap inl (path_sigma_hprop (_; _) (_; _) e)). }
    rewrite f. exact (ennreal_mult_one_l _).
  Qed.

  Lemma integrable_reflect_lebesgue `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (W : R -> R) `{!IsIntegrable lebesgue W}
    : IsIntegrable lebesgue (fun t => W (0 - t)).
  Proof.
    pose proof (transport (fun mu => IsIntegrable mu W) epushforward_neg^ IsIntegrable0) as i.
    cbv beta in i.
    pose proof (integrable_of_pushforward (fun x => -1 * x) lebesgue W) as j.
    refine (integrable_ae_eq lebesgue (fun t => W (-1 * t)) _
              (ae_of_all lebesgue _ (fun t => ap W _))).
    cring_paths.
  Qed.

  Global Instance integrable_circle_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (g : R -> R) `{!IsIntegrable circle_measure g}
    (hp : periodic g) (x : R)
    : IsIntegrable circle_measure (fun t => g (x - t)).
  Proof.
    destruct (reflect_reduce g hp x) as [y [[l u] ek]].
    refine (transport (IsIntegrable circle_measure) ek^ _).
    pose proof (integrable_circle_window g hp (y - pi) l u) as iW.
    pose proof (integrable_reflect_lebesgue _ (IsIntegrable0 := iW)) as i1.
    pose proof (integrable_translate y _ (IsIntegrable0 := i1)) as i2.
    pose proof (integrable_ae_eq lebesgue _ _ (reflect_window_ae g y)
                  (IsIntegrable0 := i2)) as i3.
    exact (integrable_with_density lebesgue (rind circle_set) (rind_nonneg circle_set) _).
  Qed.

  Lemma integral_circle_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (g : R -> R) `{!IsIntegrable circle_measure g}
    (hp : periodic g) (x : R)
    : integral circle_measure (fun t => g (x - t)) = integral circle_measure g.
  Proof.
    destruct (reflect_reduce g hp x) as [y [[l u] ek]].
    rewrite ek.
    pose proof (integrable_circle_window g hp (y - pi) l u) as iW.
    pose proof (measurable_reflect _ 0
                  (IsMeasurableMap0 := integrable_measurable lebesgue
                     (f := fun t => g t * rind (ico (y - pi) (y - pi + 2 * pi)) t))) as mr.
    cbn beta in mr.
    refine (integral_with_density lebesgue (rind circle_set) (rind_nonneg circle_set) _ @ _).
    refine ((integral_ae_eq lebesgue _ _ (reflect_window_ae g y))^ @ _).
    refine (integral_translate y
              (fun t => g (0 - t) * rind (ico (y - pi) (y - pi + 2 * pi)) (0 - t)) @ _).
    assert (e : (fun t => g (0 - t) * rind (ico (y - pi) (y - pi + 2 * pi)) (0 - t))
                = fun t => (fun v => g v * rind (ico (y - pi) (y - pi + 2 * pi)) v) (- t)).
    { apply path_forall. intros t.
      assert (n : 0 - t = - t) by cring_paths.
      rewrite n. reflexivity. }
    rewrite e.
    refine (integral_reflect (fun t => g t * rind (ico (y - pi) (y - pi + 2 * pi)) t) @ _).
    exact (integral_circle_window g hp (y - pi) l u).
  Qed.

  (** Reflecting twice gives [g] back, at the universes of a reflection's integral. *)
  Lemma integrable_circle_lift `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (g : R -> R) `{!IsIntegrable circle_measure g} (hp : periodic g)
    : IsIntegrable circle_measure g.
  Proof.
    pose proof (integrable_circle_reflect g hp 0) as i1.
    pose proof (integrable_circle_reflect _ (IsIntegrable0 := i1) (periodic_reflect g hp 0) 0) as i2.
    refine (transport (IsIntegrable circle_measure) (path_forall _ _ (fun t => ap g _)) i2).
    cring_paths.
  Qed.

  (** A continuous kernel of period [2π] is bounded, so it keeps a function integrable. *)
  Global Instance integrable_circle_kernel `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (u : R -> R) (hu : forall t, continuity_pt u t)
    (hup : periodic u) (g : R -> R) `{!IsIntegrable circle_measure g}
    : IsIntegrable circle_measure (fun t => u t * g t).
  Proof.
    pose proof (periodic_bounded u hu hup) as bd.
    strip_truncations. destruct bd as [B [pB bB]].
    pose proof (measurable_of_continuity_pt u hu).
    pose proof (integrable_scal circle_measure B g) as i.
    refine (integrable_dominated circle_measure _ (fun t => B * g t) _).
    intros t. rewrite !Rabs_mult, (Rabs_pos_eq B (Rlt_le_incl _ _ pB)).
    exact (Rmult_le_compat_r _ _ _ (Rabs_pos _) (bB t)).
  Qed.

End CircleReflect.

(** * 2. Examples *)

Section Examples.

  Context `{HasTrChoice 0 nat}.

  (** [cos] reflected about [0] is [cos] of [- t], with the same integral. *)
  Example circle_reflect_cos `{lem : ExcludedMiddle} `{ua : Univalence}
    : integral circle_measure (fun t => cos (0 - t)) = integral circle_measure cos.
  Proof.
    pose proof (integrable_circle_continuous cos continuity_pt_cos).
    exact (integral_circle_reflect cos (fun y => snd (sin_cos_two_pi y)) 0).
  Qed.

End Examples.
