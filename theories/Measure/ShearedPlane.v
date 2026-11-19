(** Sheared products on the plane: for integrable [h] and [g] on [R], the map
    [(x, u) ↦ h (x − e u) g (u)] is integrable on [R × R] ([integrable_sheared_gen]).
    [Measure/ShearedPlaneLimit] goes on to the difference with [h x g u] and its iterated
    integral.

    These are measure-theoretic steps of the smoothing argument in [Fourier/GaussL1], which
    takes [g] to be the Gaussian; nothing here names a kernel.

    Several lemmas take their own [HasTrChoice] binder, and [integrable_lift],
    [integrable_relevel], [choice_relevel], [choice_lift] and [integral_relevel] repeat a fact
    at another universe level: the steps through Fubini and through translation want [h],
    choice and the inner integral at levels that one binder cannot give (pitfalls.md,
    Universes).

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), 11.74.

    Contents:
    1. The shear on the plane
    2. Universe levels

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle Dist.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder.
From Quince.Measure Require Import MeasurableMap Borel ExtendedReal ExtendedArith ExtendedSeries
  MeasurableExtended Measure Integral IntegralAdditive IntegralScaling MeasurableReal Integrable
  IntegralLinear LpIntegrable LebesgueBorel IntegralTranslate IntegralDilate DominatedConvergence
  TranslateContinuous ProductSigma ProductMeasure ProductSigmaFinite Tonelli Fubini LebesgueVec
  LinearChange ComplexFubini.

Local Open Scope hierarchy_scope.

(** The same choice, at a lower level of its family and any level of its output (pitfalls.md,
    Universes). Moved here from [Fourier/GaussL2]. *)
Lemma choice_lift@{a b c d e f | b <= e, a <= c, e <= c, b <= f, d <= f}
  `{ch : HasTrChoice@{a e c} 0 nat} : HasTrChoice@{d b f} 0 nat.
Proof.
  intros B hB c.
  exact (Trunc_rec (fun t => tr t) (ch B hB (fun x => Trunc_rec (fun y => tr y) (c x)))).
Qed.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Section ShearedPlane.

  Local Notation en n := (/ INR (S n)).

  (** * 1. The shear on the plane *)

  Local Instance ismeasure_prod_lebesgue `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} : IsMeasure
    (prod_measure lebesgue lebesgue)
    := ismeasure_prod_measure_sf lebesgue lebesgue exhaustion_lebesgue.

  Local Lemma measurable_shear `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (e : R)
    : IsMeasurableMap (fun p : R * R => fst p - e * snd p).
  Proof.
    pose proof (measurable_fst (X := R) (Y := R)) as a.
    pose proof (measurable_snd (X := R) (Y := R)) as b.
    pose proof (measurable_real_scal e (@snd R R)) as c.
    pose proof (measurable_real_opp (fun p : R * R => e * snd p)) as d.
    exact (measurable_real_plus (@fst R R) (fun p : R * R => - (e * snd p))).
  Qed.

  Local Lemma measurable_sheared `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (h g : R -> R) `{!IsMeasurableMap h}
    `{!IsMeasurableMap g} (e : R)
    : IsMeasurableMap (fun p : R * R => h (fst p - e * snd p) * g (snd p)).
  Proof.
    pose proof (measurable_snd (X := R) (Y := R)) as b.
    pose proof (measurable_shear e).
    pose proof (measurable_compose (fun p : R * R => fst p - e * snd p) h) as m1.
    pose proof (measurable_compose (@snd R R) g) as m2.
    exact (measurable_real_mult _ (g o snd)).
  Qed.

  Local Lemma sheared_section `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (A g : R -> R) `{!IsMeasurableMap A}
    (ng : forall u, 0 ≤ g u) (e r u : R)
    (hr : lintegral lebesgue (fun x => of_real (A x)) = of_real r)
    : lintegral lebesgue (fun x => of_real (A (x - e * u) * g u)) = of_real r * of_real (g u).
  Proof.
    assert (ex : forall x, of_real (A (x - e * u) * g u)
                           = of_real (g u) * of_real (A (x - e * u))).
    { intros x. rewrite (Rmult_comm (A _)). exact (of_real_mult_nonneg _ _ (ng u))^. }
    rewrite (lintegral_ext lebesgue _ _ ex).
    pose proof (measurable_of_real A) as oA.
    pose proof (measurable_compose (fun x => x - e * u) (fun x => of_real (A x))) as m1.
    rewrite (lintegral_scale_of_real lebesgue _ (ng u) _).
    rewrite (lintegral_translate (e * u) (fun x => of_real (A x))), hr.
    exact (ennreal_mult_comm _ _).
  Qed.

  Local Lemma plane_finite `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (F : R * R -> R) `{!IsMeasurableMap F} (g : R -> R)
    `{!IsIntegrable lebesgue g} (ng : forall u, 0 ≤ g u) (r : R) (nr : 0 ≤ r)
    (sec : forall u, lintegral lebesgue (fun x => of_real (F (x, u))) = of_real r * of_real (g u))
    : lintegral (prod_measure lebesgue lebesgue) (fun p => of_real (F p)) <> infty.
  Proof.
    pose proof (measurable_of_real F) as oS.
    rewrite <- (tonelli_r lebesgue exhaustion_lebesgue lebesgue exhaustion_lebesgue _).
    cbv beta.
    rewrite (lintegral_ext lebesgue _ _ sec).
    pose proof (integrable_abs lebesgue g) as iaG.
    pose proof (integrable_measurable lebesgue (f := fun u => Rabs (g u))) as mG.
    pose proof (measurable_of_real (fun u => Rabs (g u))) as oG.
    assert (eS : (fun u => of_real r * of_real (g u))
                 = fun u => of_real r * of_real (Rabs (g u))).
    { apply path_forall. intros u. rewrite (Rabs_pos_eq _ (ng u)). reflexivity. }
    rewrite eS, (lintegral_scale_of_real lebesgue _ nr _).
    rewrite (of_real_to_real _ (integrable_finite lebesgue (f := g)))^.
    rewrite (of_real_mult_nonneg _ _ nr).
    exact (of_real_ne_infty _).
  Qed.

  Local Lemma sheared_plane `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (A g : R -> R) (mA1 mA2 : IsMeasurableMap A)
    `{!IsIntegrable lebesgue g} (ng : forall u, 0 ≤ g u) (e r : R) (nr : 0 ≤ r)
    (hr : lintegral lebesgue (fun x => of_real (A x)) = of_real r)
    : lintegral (prod_measure lebesgue lebesgue)
        (fun p => of_real (A (fst p - e * snd p) * g (snd p))) <> infty.
  Proof.
    pose proof (integrable_measurable lebesgue (f := g)) as mg.
    pose proof (measurable_sheared A g e (IsMeasurableMap0 := mA1)) as mS.
    pose proof (plane_finite (fun p : R * R => A (fst p - e * snd p) * g (snd p)) g ng r nr) as pf.
    refine (pf _). intros u. clear pf.
    exact (sheared_section A g ng e r u hr (IsMeasurableMap0 := mA2)).
  Qed.

  Local Lemma integrable_sheared_aux `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (h g : R -> R) (mh : IsMeasurableMap h)
    (mA1 mA2 : IsMeasurableMap (fun x => Rabs (h x))) `{!IsIntegrable lebesgue g}
    (ng : forall u, 0 ≤ g u) (e r : R) (nr : 0 ≤ r)
    (hr : lintegral lebesgue (fun x => of_real (Rabs (h x))) = of_real r)
    : IsIntegrable (prod_measure lebesgue lebesgue)
        (fun p : R * R => h (fst p - e * snd p) * g (snd p)).
  Proof.
    pose proof (integrable_measurable lebesgue (f := g)) as mg.
    pose proof (measurable_sheared h g e) as mF.
    refine (Build_IsIntegrable _ _ mF _).
    assert (eF : (fun p : R * R => of_real (Rabs (h (fst p - e * snd p) * g (snd p))))
                 = fun p => of_real (Rabs (h (fst p - e * snd p)) * g (snd p))).
    { apply path_forall. intros p. apply ap.
      rewrite Rabs_mult, (Rabs_pos_eq (g _) (ng _)). reflexivity. }
    rewrite eF.
    exact (sheared_plane (fun x => Rabs (h x)) g mA1 mA2 ng e r nr hr).
  Qed.

  Lemma integrable_lift `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (h : R -> R) (I : IsIntegrable lebesgue h)
    : IsIntegrable lebesgue h.
  Proof.
    assert (n1 : (- 1 : R) <> 0).
    { intros q. pose proof Rlt_0_1 as o1. rewrite <- (Ropp_involutive 1), q, Ropp_0 in o1.
      exact (Rlt_irrefl _ o1). }
    pose proof (integrable_dilate (- 1) n1 h) as j1.
    pose proof (integrable_dilate (- 1) n1 (fun x => h (- 1 * x))) as j2.
    assert (q : forall x, h (- 1 * (- 1 * x)) = h x) by (intros x; apply ap; cring_paths).
    exact (integrable_ext lebesgue _ _ q).
  Qed.

  Theorem integrable_sheared_gen `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (h g : R -> R) `{!IsIntegrable lebesgue h}
    `{!IsIntegrable lebesgue g} (ng : forall u, 0 ≤ g u) (e : R)
    : IsIntegrable (prod_measure lebesgue lebesgue)
        (fun p : R * R => h (fst p - e * snd p) * g (snd p)).
  Proof.
    exact (integrable_sheared_aux h g (integrable_measurable lebesgue (f := h) (IsIntegrable :=
      (integrable_lift h IsIntegrable0)))
             (measurable_real_abs h (IsMeasurableMap0 := (integrable_measurable lebesgue (f := h)
               (IsIntegrable := (integrable_lift h IsIntegrable0)))))
             (measurable_real_abs h (IsMeasurableMap0 := (integrable_measurable lebesgue (f := h)
               (IsIntegrable := (integrable_lift h IsIntegrable0)))))
             ng e _ (to_real_nonneg _)
             (of_real_to_real _ (integrable_finite lebesgue (f := h) (IsIntegrable :=
               (integrable_lift h IsIntegrable0))))^).
  Qed.

  (** * 2. Universe levels *)

  (** The same limit, at another universe level of [Un_cv]. *)
  Lemma Un_cv_relevel `{lem : ExcludedMiddle} `{ua : Univalence}
    (w : nat -> R) (l : R) (c : Un_cv w l) : Un_cv w l.
  Proof.
    intros eps pe. pose proof (c eps pe) as t. strip_truncations. destruct t as [N t].
    exact (tr (N; t)).
  Qed.

  (** The same choice, at a lower universe level (pitfalls.md, Universes). *)
  Lemma choice_relevel `{ch : HasTrChoice 0 nat} : HasTrChoice 0 nat.
  Proof.
    intros B hB c. exact (ch B hB c).
  Qed.

  (** [integrable_lift] followed by a translation by [0]: the dilation reads the input at the
      levels of [ch1], the translation gives the output at those of [ch2], so the input's and
      the output's levels of [lebesgue] are independent (pitfalls.md, Universes). *)
  Lemma integrable_relevel `{lem : ExcludedMiddle} `{ua : Univalence}
    `{ch1 : HasTrChoice 0 nat} `{ch2 : HasTrChoice 0 nat}
    (h : R -> R) (I : IsIntegrable lebesgue h) : IsIntegrable lebesgue h.
  Proof.
    pose proof (integrable_lift h I (HasTrChoice0 := ch1)) as l.
    pose proof (integrable_translate 0 h (IsIntegrable0 := l) (HasTrChoice0 := ch2)) as t.
    refine (integrable_ext lebesgue _ _ _ (IsIntegrable0 := t)).
    intros x. apply ap. cring_paths.
  Qed.

  (** One integral at two universe levels of [lebesgue] (pitfalls.md, Universes). *)
  Lemma integral_relevel `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (f : R -> R) (m : IsMeasurableMap f)
    : integral lebesgue f = integral lebesgue f.
  Proof.
    refine (_ @ integral_translate 0 f).
    apply ap, path_forall. intros x. apply ap. cring_paths.
  Qed.

End ShearedPlane.
