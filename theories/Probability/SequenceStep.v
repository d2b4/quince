(** One coordinate of a sequence of cylinders. For measures [μ k] of
    mass 1 and a tail [c], if decreasing cylinders [D N] of [nat -> A]
    keep mass [seq_cyl_mass μ c (D N)] at least [2d], some first
    coordinate [x] leaves each section of [D N] at [x] mass at least [d]
    under the shifted measures ([seq_cyl_step]). The section masses
    [g N x] are measurable and at most [1] and integrate to the mass of
    [D N] (Probability/SequenceCylinder's [seq_cyl_mass_section]), so the
    set where [g N] exceeds [d] has [μ 0]-mass at least [d]
    ([lintegral_le_level]); these sets decrease with [N], so by
    continuity from above (Measure/MeasureContinuity) their intersection
    has mass at least [d], and so a point. Probability/SequenceContinuity
    repeats the step by dependent choice.

    Original.

    Contents:
    1. A function at most [1]
    2. The masses of the sections
    3. One coordinate

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Notations Orders Subsets NatSeq.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Analysis Require Import LimitOrder.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap ExtendedReal ExtendedArith
  ExtendedSeries Measure SimpleIntegral Integral IntegralScaling IntegralAE ExtendedToReal
  MeasureContinuity ProductSigma ProductMeasure SetAlgebra MeasurableExtended.
From Quince.Probability Require Import SequenceProduct SequenceCylinder.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_seq_small.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.
#[local] Existing Instance measurable_ennreal.

(** * 1. A function at most [1] *)

Section Level.

  (** A function at most [1] integrates to at most the mass where it
      exceeds [t], plus [t] times the whole mass. *)
  Lemma lintegral_le_level `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (nu : (X -> HProp) -> ennreal)
      `{IsMeasure0 : !IsMeasure nu}
      (g : X -> ennreal) `{!IsMeasurableMap g} (hg : forall x, g x ≤ 1)
    (t : nonneg_real)
    : lintegral nu g ≤ nu (level_above g (inl t)) + inl t * nu ⊤.
  Proof.
    assert (k : {one : nonneg_real & (1 : ennreal) = inl one}) by (eexists; reflexivity).
    destruct k as [one eo].
    pose (S := level_above g (inl t)).
    pose proof (measurable_level_above g t) as mS.
    transitivity (lintegral nu (srep_value ((one, S) :: (t, ⊤) :: nil)%list)).
    - apply lintegral_mono. intros x. cbn [srep_value].
      rewrite (indicator_in ⊤ x tt), ennreal_plus_zero_r, ennreal_mult_one_r.
      destruct (LEM (S x) _) as [s | s].
      + rewrite (indicator_in S x s), ennreal_mult_one_r, <- eo.
        exact (transitivity (hg x) (ennreal_le_plus_r _ _)).
      + rewrite (indicator_out S x s), ennreal_mult_zero_r, ennreal_plus_zero_l.
        destruct (LEM (g x ≤ inl t) _) as [l | l]; [exact l | destruct (s l)].
    - rewrite (lintegral_srep nu ((one, S) :: (t, ⊤) :: nil)%list (mS, (measurable_top, tt))).
      unfold srep_integral. cbn [srep_integral_on]. rewrite ennreal_plus_zero_r, <- eo.
      rewrite (emeasure_ext nu (S ⊓ ⊤) S (fun x w => fst w) (fun x a => (a, tt))).
      rewrite (emeasure_ext nu (⊤ ⊓ ⊤) ⊤ (fun x w => fst w) (fun x a => (a, tt))).
      rewrite ennreal_mult_one_l. exact (reflexivity _).
  Qed.
End Level.

(** * 2. The masses of the sections *)

Section Sections.

  Lemma measurable_seq_cyl_mass_section `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A} (mu : nat -> (A -> HProp) -> ennreal)
      (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      (E : (nat -> A) -> HProp) (cE : is_seq_cylinder E)
    : IsMeasurableMap (fun x => seq_cyl_mass (seq_tail mu) c (seq_section E x)).
  Proof.
    destruct cE as [mE rE]. strip_truncations. destruct rE as [n hE].
    pose proof (reads_below_mono n (S n) (leq_succ_r (leq_refl n)) E hE) as hE'.
    assert (p : (fun x => seq_cyl_mass (seq_tail mu) c (seq_section E x))
                = (fun x => seq_prod n (seq_tail mu) c (seq_section E x))).
    { apply path_forall. intros x.
      exact (seq_cyl_mass_eq (seq_tail mu) c (fun k => hmu (S k)) n _
               (reads_below_section n E hE' x)). }
    rewrite p.
    pose proof (ismassone_seq_prod n (seq_tail mu) c (fun k => hmu (S k))) as [mnu tnu].
    pose proof (ismeasure_seq_change _ mnu) as mnu'.
    exact (measurable_section_measure _ (mass_one_finite _ (mnu', tnu))
             (fun p : A * (nat -> A) => E (seq_cons (fst p) (snd p))) (measurable_seq_cons E mE)).
  Qed.

  Lemma seq_cyl_mass_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A} (mu : nat -> (A -> HProp) -> ennreal)
      (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      (E : (nat -> A) -> HProp) (cE : is_seq_cylinder E)
    : seq_cyl_mass mu c E ≤ 1.
  Proof.
    rewrite <- (seq_cyl_mass_top mu c hmu).
    exact (seq_cyl_mass_mono mu c hmu E ⊤ cE (setalg_top _) (fun _ _ => tt)).
  Qed.
End Sections.

(** * 3. One coordinate *)

Section Step.

  (** If a decreasing sequence of cylinders keeps mass at least [2d],
      some first coordinate leaves every section mass at least [d]. *)
  Theorem seq_cyl_step `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A} (mu : nat -> (A -> HProp) -> ennreal)
      (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      (D : nat -> (nat -> A) -> HProp) (cD : forall N, is_seq_cylinder (D N))
    (dec : forall N, subset (D (S N)) (D N)) (d : R) (pd : 0 < d)
    (h : forall N, of_real (d + d) ≤ seq_cyl_mass mu c (D N))
    : merely {x : A & forall N, of_real d ≤ seq_cyl_mass (seq_tail mu) c (seq_section (D N) x)}.
  Proof.
    pose (g := fun N x => seq_cyl_mass (seq_tail mu) c (seq_section (D N) x)).
    pose proof (fun N => measurable_seq_cyl_mass_section mu c hmu (D N) (cD N)) as mg.
    pose proof (fun N x => seq_cyl_mass_le_one (seq_tail mu) c (fun k => hmu (S k))
                             _ (seq_cylinder_section (D N) (cD N) x)) as g1.
    pose (t := (d; Rlt_le_incl _ _ pd) : nonneg_real).
    pose (Lv := fun N => level_above (g N) (inl t)).
    destruct (hmu 0%nat) as [m0 t0].
    pose proof (fun N => measurable_level_above (g N) t (IsMeasurableMap0 := mg N)) as mS.
    (* Where [g N] exceeds [d], [mu 0] is at least [d], by the bound of section 1. *)
    assert (mk : forall N, of_real (d + d) ≤ mu 0%nat (Lv N) + inl t).
    { intros N. refine (transitivity (h N) _).
      pose proof (cD N) as [_ r]. strip_truncations. destruct r as [n hn].
      rewrite (seq_cyl_mass_section mu c hmu n (D N) hn).
      pose proof (lintegral_le_level (mu 0%nat) (g N) (IsMeasurableMap0 := mg N) (g1 N) t) as L.
      rewrite t0, ennreal_mult_one_r in L. exact L. }
    pose proof (fun U (mU : is_measurable U) => mass_one_finite (mu 0%nat) (hmu 0%nat) U mU) as f0.
    pose (r := fun U => to_real (mu 0%nat U)).
    pose proof (isfinitemeasure_to_real_measurable (mu 0%nat) f0) as fr.
    assert (rk : forall N, d ≤ r (Lv N)).
    { intros N. pose proof (mk N) as L.
      rewrite <- (of_real_to_real _ (f0 _ (mS N))) in L.
      pose proof (to_real_nonneg (mu 0%nat (Lv N))) as r0.
      change (inl t) with (fin d (Rlt_le_incl _ _ pd)) in L.
      rewrite (of_real_fin _ r0), fin_plus, <- of_real_fin in L.
      assert (q1 : 0 ≤ d + d) by linarith.
      assert (q2 : 0 ≤ to_real (mu 0%nat (Lv N)) + d) by linarith.
      pose proof (of_real_le_reflect _ _ q1 q2 L) as L'.
      unfold r. linarith. }
    (* The sets decrease, so their intersection keeps mass [d]. *)
    assert (dS : forall N, subset (Lv (N.+1)%nat) (Lv N)).
    { intros N x s l. refine (s (transitivity _ l)).
      exact (seq_cyl_mass_mono (seq_tail mu) c (fun k => hmu (S k)) _ _
               (seq_cylinder_section _ (cD _) x) (seq_cylinder_section _ (cD _) x)
               (fun w => dec N (seq_cons x w))). }
    pose proof (measure_continuous_above r Lv mS dS) as cv.
    pose proof (Un_cv_ge_const _ _ _ cv rk) as lim.
    destruct (LEM (merely {x : A & inf_seq Lv x}) _) as [ne | e].
    - refine (Trunc_functor (-1) _ ne). intros [x s]. refine (x; fun N => _).
      change (of_real d) with (of_real t.1). rewrite (of_real_fin _ t.2).
      exact (ennreal_not_le _ _ (s N)).
    - assert (z : r (inf_seq Lv) = 0).
      { unfold r. rewrite (emeasure_empty (mu 0%nat) _ e). exact to_real_zero. }
      rewrite z in lim. destruct (Rlt_not_le _ _ pd lim).
  Qed.
End Step.
