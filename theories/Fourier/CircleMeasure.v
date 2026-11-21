(** The measure of the circle, and the integrals of [cos] and [sin] against
    it. [circle_measure] is Lebesgue measure with density the indicator of
    [[-π, π)], so every set has finite measure and the integral of a continuous
    function is its Riemann integral over [[-π, π]]. Against it,
    [∫ cos (t x)] is [2π] at [t = 0] and [0] at a non-zero difference of whole
    numbers, and [∫ sin (t x)] is [0] at every difference of whole numbers.

    Original over [Measure/WithDensity], [Measure/LebesgueRiemann] and
    [Fourier/TrigIntegrals]. S. Axler, Measure, Integration & Real Analysis
    (GTM 282, 2020), author's PDF dated 12 June 2026, 11.1, p. 340, works in
    [L²((-π, π])], which differs from this measure's [L²] by a null set.

    Contents:
    1. The measure
    2. Continuous functions
    3. The integrals of [cos] and [sin]
    4. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity TrigSeries TrigIdentities TrigBounds Pi Integral
  IntegralContinuous.
From Quince.Measure Require Import MeasurableMap Borel MeasurableReal ExtendedReal ExtendedSeries
  Measure Integral Integrable IntegralLinear IndicatorReal LebesgueBorel LebesgueIntervals
  LebesgueRiemann LebesgueContinuous WithDensity.
From Quince.Fourier Require Import TrigIntegrals.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** Two whole numbers are equal, or their difference is a positive whole
    number or its negative. *)
Lemma INR_difference `{lem : ExcludedMiddle} `{ua : Univalence} (a b : nat)
  : (a = b) + {d : nat & INR a - INR b = INR (S d)} + {d : nat & INR a - INR b = - INR (S d)}.
Proof.
  revert b. induction a as [| a IH]; intros b; destruct b as [| b].
  - exact (inl (inl idpath)).
  - refine (inr (b; _)). cbn. cring_paths.
  - refine (inl (inr (a; _))). cbn. cring_paths.
  - destruct (IH b) as [[e | [d e]] | [d e]].
    + exact (inl (inl (ap S e))).
    + refine (inl (inr (d; _))). refine (_ @ e). cbn. cring_paths.
    + refine (inr (d; _)). refine (_ @ e). cbn. cring_paths.
Qed.

Section CircleMeasure.

  Context `{HasTrChoice 0 nat}.

  (** * 1. The measure *)

  Definition circle_set `{lem : ExcludedMiddle} `{ua : Univalence} : R -> HProp := ico (- pi) pi.

  Global Instance measurable_rind_circle `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap (rind circle_set)
    := measurable_rind circle_set (measurable_ico _ _).

  Definition circle_measure `{lem : ExcludedMiddle} `{ua : Univalence} : (R -> HProp) -> ennreal
    := with_density lebesgue (rind circle_set).

  Global Instance ismeasure_circle `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasure circle_measure
    := ismeasure_with_density lebesgue (rind circle_set).

  Lemma circle_measure_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      (U : R -> HProp) : circle_measure U <> infty.
  Proof.
    refine (finite_le _ (lebesgue circle_set) _ (lebesgue_ico_finite _ _)).
    rewrite <- (lintegral_rind lebesgue circle_set (measurable_ico _ _)).
    apply lintegral_mono. intros x. apply of_real_le.
    pose proof (Rmult_le_compat_l _ _ _ (rind_nonneg circle_set x) (rind_le_one U x)) as l.
    exact (transport (fun t => _ ≤ t) (Rmult_1_r _) l).
  Qed.

  Lemma integral_circle `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) `{!IsMeasurableMap g}
    : integral circle_measure g = integral lebesgue (piece g (- pi) pi).
  Proof.
    refine (integral_with_density lebesgue (rind circle_set) (rind_nonneg circle_set) g @ _).
    apply integral_ext. intros x. unfold piece, circle_set. exact (Rmult_comm _ _).
  Qed.

  (** * 2. Continuous functions *)

  Lemma integrable_circle_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (hf : forall x, continuity_pt f x)
    : IsIntegrable circle_measure f.
  Proof.
    pose proof (measurable_of_continuity_pt f hf).
    pose proof (integrable_piece f (locally_bounded_continuous f hf) (- pi) pi) as i.
    refine (integrable_with_density lebesgue (rind circle_set) (rind_nonneg circle_set) f
              (IsIntegrable0 := _)).
    refine (transport (IsIntegrable lebesgue) (path_forall _ _ _) i).
    intros x. unfold piece, circle_set. exact (Rmult_comm _ _).
  Qed.

  Lemma integral_circle_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (hf : forall x, continuity_pt f x)
    (pr : Riemann_integrable f (- pi) pi)
    : integral circle_measure f = RiemannInt f (- pi) pi pr.
  Proof.
    pose proof (measurable_of_continuity_pt f hf).
    rewrite (integral_circle f).
    exact (lebesgue_riemann f (locally_bounded_continuous f hf) (- pi) pi pr)^.
  Qed.

  (** * 3. The integrals of [cos] and [sin] *)

  Local Lemma minus_pi_le_pi `{lem : ExcludedMiddle} `{ua : Univalence} : - pi ≤ pi.
  Proof.
    pose proof pi_pos. linarith.
  Qed.

  Lemma circle_cos_S `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) : integral circle_measure (fun x => cos (INR (S k) * x)) = 0.
  Proof.
    pose (pr := continuity_implies_RiemannInt (fun x => cos (INR (S k) * x)) (- pi) pi
                  minus_pi_le_pi
                  (fun x _ _ => continuity_pt_cos_freq _ x)).
    rewrite (integral_circle_continuous _ (continuity_pt_cos_freq _) pr).
    exact (RiemannInt_cos_freq k pr).
  Qed.

  Lemma circle_sin_INR `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) : integral circle_measure (fun x => sin (INR k * x)) = 0.
  Proof.
    pose (pr := continuity_implies_RiemannInt (fun x => sin (INR k * x)) (- pi) pi minus_pi_le_pi
                  (fun x _ _ => continuity_pt_sin_freq _ x)).
    rewrite (integral_circle_continuous _ (continuity_pt_sin_freq _) pr).
    exact (RiemannInt_sin_freq k pr).
  Qed.

  Lemma circle_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) : integral circle_measure (fun _ => c) = c * (2 * pi).
  Proof.
    pose proof (measurable_of_continuity_pt _ (continuity_pt_const c)).
    rewrite (integral_circle (fun _ => c)).
    refine (integral_ext _ _ _ @ integral_const_piece c (- pi) pi minus_pi_le_pi @ _).
    - intros x. unfold piece. exact (Rmult_comm _ _).
    - apply ap. cring_paths.
  Qed.

  Lemma circle_cos_difference_ne `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : nat) (ne : a <> b)
    : integral circle_measure (fun x => cos ((INR a - INR b) * x)) = 0.
  Proof.
    destruct (INR_difference a b) as [[e | [d e]] | [d e]].
    - elim (ne e).
    - rewrite e. exact (circle_cos_S d).
    - refine (_ @ circle_cos_S d). apply ap. apply path_forall. intros x.
      rewrite e. refine (_ @ snd (sin_cos_neg _)). apply ap. cring_paths.
  Qed.

  Lemma circle_cos_difference_eq `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat)
    : integral circle_measure (fun x => cos ((INR a - INR a) * x)) = 2 * pi.
  Proof.
    refine (_ @ circle_const 1 @ _).
    - apply ap. apply path_forall. intros x.
      assert (e : (INR a - INR a) * x = 0) by cring_paths.
      rewrite e. exact cos_0.
    - cring_paths.
  Qed.

  Lemma circle_sin_difference `{lem : ExcludedMiddle} `{ua : Univalence} (a b : nat)
    : integral circle_measure (fun x => sin ((INR a - INR b) * x)) = 0.
  Proof.
    destruct (INR_difference a b) as [[e | [d e]] | [d e]].
    - destruct e. refine (_ @ circle_sin_INR 0%nat). apply ap. apply path_forall. intros x.
      apply ap. cbn. cring_paths.
    - rewrite e. exact (circle_sin_INR (S d)).
    - assert (r : integral circle_measure (fun x => sin ((INR a - INR b) * x))
                  = integral circle_measure (fun x => - sin (INR (S d) * x))).
      { apply ap. apply path_forall. intros x. rewrite e.
        refine (_ @ fst (sin_cos_neg _)). apply ap. cring_paths. }
      rewrite r, integral_opp, circle_sin_INR. cring_paths.
  Qed.

  (** The product formulas under the integral. *)

  Local Lemma integral_half_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R)
    (hf : forall x, continuity_pt f x) (hg : forall x, continuity_pt g x)
    : integral circle_measure (fun x => (f x + g x) / 2)
      = (integral circle_measure f + integral circle_measure g) / 2.
  Proof.
    pose proof (integrable_circle_continuous f hf).
    pose proof (integrable_circle_continuous g hg).
    pose proof (measurable_of_continuity_pt f hf).
    pose proof (measurable_of_continuity_pt g hg).
    assert (e : (fun x => (f x + g x) / 2) = (fun x => / 2 * (f x + g x))).
    { apply path_forall. intros x. cring_paths. }
    rewrite e, (integral_scal circle_measure (/ 2) (fun x => f x + g x)),
      (integral_plus circle_measure f g).
    cring_paths.
  Qed.

  Lemma circle_cos_cos `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R)
    : integral circle_measure (fun x => cos (a * x) * cos (b * x))
      = (integral circle_measure (fun x => cos ((a - b) * x))
         + integral circle_measure (fun x => cos ((a + b) * x))) / 2.
  Proof.
    rewrite <- (integral_half_plus _ _ (continuity_pt_cos_freq _) (continuity_pt_cos_freq _)).
    apply ap. apply path_forall. intros x.
    rewrite cos_cos_product. apply (ap (fun t => t / 2)).
    assert (e1 : a * x - b * x = (a - b) * x) by cring_paths.
    assert (e2 : a * x + b * x = (a + b) * x) by cring_paths.
    rewrite e1, e2. reflexivity.
  Qed.

  Lemma circle_sin_sin `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R)
    : integral circle_measure (fun x => sin (a * x) * sin (b * x))
      = (integral circle_measure (fun x => cos ((a - b) * x))
         - integral circle_measure (fun x => cos ((a + b) * x))) / 2.
  Proof.
    rewrite <- (integral_opp circle_measure (fun x => cos ((a + b) * x))).
    rewrite <- (integral_half_plus _ _ (continuity_pt_cos_freq _)
                  (fun x => continuity_pt_opp _ x (continuity_pt_cos_freq _ x))).
    apply ap. apply path_forall. intros x.
    rewrite sin_sin_product. apply (ap (fun t => t / 2)).
    assert (e1 : a * x - b * x = (a - b) * x) by cring_paths.
    assert (e2 : a * x + b * x = (a + b) * x) by cring_paths.
    rewrite e1, e2. reflexivity.
  Qed.

  Lemma circle_sin_cos `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R)
    : integral circle_measure (fun x => sin (a * x) * cos (b * x))
      = (integral circle_measure (fun x => sin ((a + b) * x))
         + integral circle_measure (fun x => sin ((a - b) * x))) / 2.
  Proof.
    rewrite <- (integral_half_plus _ _ (continuity_pt_sin_freq _) (continuity_pt_sin_freq _)).
    apply ap. apply path_forall. intros x.
    rewrite sin_cos_product. apply (ap (fun t => t / 2)).
    assert (e1 : a * x - b * x = (a - b) * x) by cring_paths.
    assert (e2 : a * x + b * x = (a + b) * x) by cring_paths.
    rewrite e1, e2. reflexivity.
  Qed.

End CircleMeasure.

(** * 4. Examples *)

Example circle_set_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat} (x : R)
  : circle_set x = ico (- pi) pi x
  := idpath.

Example circle_measure_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (U : R -> HProp)
  : circle_measure U = with_density lebesgue (rind circle_set) U
  := idpath.
