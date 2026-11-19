(** The product of two measures, the second with every set finite. For
    a measurable [E ⊆ X × Y] the map [x ↦ ν(E_x)] into [[0, ∞]] is
    measurable, read through the real-valued finite measure [to_real ∘ ν]
    of Measure/SectionMeasure, and the product measure gives [E] its
    integral [∫ ν(E_x) dμ]. Whenever these maps are measurable, as they
    are also for σ-finite [ν] (Measure/ProductSigmaFinite), it is a
    measure: the sections of a disjoint
    union are the disjoint unions of the sections, so by countable
    additivity of [ν] and monotone convergence the integral of the union
    is the sum of the integrals. On a rectangle [A × B] the section is
    [B] over [A] and empty elsewhere, so for [ν(B)] finite the value is
    [μ(A) ν(B)]. Finiteness is asked of [ν] on measurable subsets only.

    Original; Folland, *Real Analysis*, section 2.5 (Theorem 2.36), for
    the statements; FormalML ProbTheory/ProductSpace
    ([explicit_product_measure_fst], [product_measure_product], commit
    8ee433dc) read for the shape.

    Contents:
    1. Measures of sections
    2. The product measure
    3. Rectangles

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets RangeSum.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra SigmaGenerated MeasurableMap
  Borel FiniteMeasure ExtendedReal ExtendedSup ExtendedSeries Measure MeasurableExtended
  SimpleIntegral Integral IntegralAdditive IntegralScaling ExtendedToReal WithDensity
  ProductSigma SectionMeasure.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_prod.

(** * 1. Measures of sections *)

Definition prod_measure `{lem : ExcludedMiddle} `{ua : Univalence} {X Y : Type} `{Measurable X}
  (mu : (X -> HProp) -> ennreal) (nu : (Y -> HProp) -> ennreal) (E : X * Y -> HProp) : ennreal
  := lintegral mu (fun x => nu (section_l E x)).

Example prod_measure_at `{lem : ExcludedMiddle} `{ua : Univalence} {X Y : Type} `{Measurable X}
  (mu : (X -> HProp) -> ennreal) (nu : (Y -> HProp) -> ennreal) (E : X * Y -> HProp)
  : prod_measure mu nu E = lintegral mu (fun x => nu (section_l E x)) := idpath.

Section ProductMeasure.

  Lemma measurable_section_measure `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Y : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Y}
      `{H2 : !IsSigmaAlgebra Y} (nu : (Y -> HProp) -> ennreal) `{IsMeasure1 : !IsMeasure nu}
      (hnu : forall V, is_measurable V -> nu V <> infty)
    (E : X * Y -> HProp) (mE : measurable_prod E)
    : IsMeasurableMap (fun x => nu (section_l E x)).
  Proof.
    pose proof (isfinitemeasure_to_real_measurable nu hnu).
    pose proof (measurable_measure_section_l (fun V => to_real (nu V)) E mE).
    refine (transport IsMeasurableMap
              (path_forall _ _ (fun x => of_real_to_real _ (hnu _ (measurable_section_l E mE x))))
              (measurable_of_real (fun x => to_real (nu (section_l E x))))).
  Qed.

  (** * 2. The product measure *)

  (** A measure whenever the measures of sections are measurable. *)
  Global Instance ismeasure_prod_measure `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Y : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Y}
      `{H2 : !IsSigmaAlgebra Y} (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (nu : (Y -> HProp) -> ennreal) `{IsMeasure1 : !IsMeasure nu}
    (hsec : forall E : X * Y -> HProp, measurable_prod E
            -> IsMeasurableMap (fun x => nu (section_l E x)))
    : IsMeasure (prod_measure mu nu).
  Proof.
    snapply Build_IsMeasure.
    - unfold prod_measure.
      exact (ap (lintegral mu) (path_forall _ (fun _ => 0) (fun x => emeasure_bot))
             @ lintegral_zero mu).
    - intros E mE dE.
      pose (u := fun N x => sum_range (fun n => nu (section_l (E n) x)) N).
      assert (hm : forall n, IsMeasurableMap (fun x => nu (section_l (E n) x))).
      { intros n. exact (hsec (E n) (mE n)). }
      assert (hu : forall N, IsMeasurableMap (u N)).
      { intros N. exact (measurable_sum_range _ hm N). }
      assert (e : prod_measure mu nu (sup E) = lintegral mu (fun x => sup_seq (fun N => u N x))).
      { apply (ap (lintegral mu)). apply path_forall. intros x.
        refine (sup_seq_of_is_sup _ _ (emeasure_sigma_additive (fun n => section_l (E n) x)
                  (fun n => measurable_section_l (E n) (mE n) x) _))^.
        intros m n y. exact (dE m n (x, y)). }
      rewrite e, (lintegral_sup_seq mu u hu (fun N x => sum_range_increasing _ N)).
      unfold u. rewrite (path_forall _ _ (fun N => lintegral_sum_range mu _ hm N)).
      exact (sup_exists _).2.
  Qed.

  (** * 3. Rectangles *)

  Theorem prod_measure_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      {X Y : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {H1 : Measurable Y}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (nu : (Y -> HProp) -> ennreal)
      `{IsMeasure1 : !IsMeasure nu} (A : X -> HProp) (B : Y -> HProp) (mA : is_measurable A)
    (hB : nu B <> infty)
    : prod_measure mu nu (rect A B) = mu A * nu B.
  Proof.
    assert (k : {c : nonneg_real & nu B = inl c}).
    { revert hB.
      destruct (nu B) as [c | []]; intros hB; [exact (c; idpath) | destruct (hB idpath)]. }
    destruct k as [c eB]. rewrite eB.
    refine (_ @ lintegral_indicator mu c A mA @ ennreal_mult_comm _ _).
    unfold prod_measure. apply (ap (lintegral mu)). apply path_forall. intros x.
    change (nu (section_l (rect A B) x) = inl c * indicator A x + 0).
    rewrite ennreal_plus_zero_r. destruct (LEM (A x) _) as [a | na].
    - rewrite (indicator_in A x a), ennreal_mult_comm, ennreal_mult_one_l, <- eB.
      exact (ap nu (path_subset _ B (fun y w => snd w) (fun y w => (a, w)))).
    - rewrite (indicator_out A x na), ennreal_mult_comm, ennreal_mult_zero_l.
      refine (ap nu (path_subset _ ⊥ (fun y w => na (fst w)) (fun y w => Empty_rec w)) @ _).
      exact emeasure_bot.
  Qed.

End ProductMeasure.
