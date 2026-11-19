(** The change of variables for integrals of a C¹ diffeomorphism
    ([Differential/C1Diffeo]'s [IsC1DiffeoOn U V g h Dg Dh]):
    [∫_V f(y) dy = ∫_U f(g x) |det Dg x| dx] for measurable
    [f : Rⁿ → [0, ∞]] ([lintegral_diffeo]) and for measurable real [f]
    ([integral_diffeo]), where [f] is integrable on [V] exactly when
    [(f ∘ g) |det Dg|] is on [U] ([integrable_diffeo],
    [integrable_of_diffeo]). Lebesgue measure on [V], as the measure of
    density [1_V], pushed forward along [h] (extended by [0] off [V],
    Differential/DiffeoMeasurable's [diffeo_ext]), is
    Differential/DiffeoMeasurableEq's [det_measure U Dg] on the
    measurable sets, by [lebesgue_vec_diffeo]
    ([pushforward_det_measure]). So Measure/ChangeOfVariables'
    [lintegral_pushforward], Measure/MeasureAgree's [lintegral_agree] and
    Measure/WithDensity's [lintegral_with_density] give
    [∫_V φ(h y) dy = ∫_U φ |det Dg|] ([lintegral_diffeo_compose]); with
    [φ = f ∘ g], [g] extended by [0] off [U], this is the change of
    variables. The real form takes positive and negative parts.

    Original, following Sjamaar, *Manifolds and Differential Forms*,
    revised edition (Cornell, 2017), section B.5, Theorem B.9, p. 151,
    read in the rendered page: for [U], [V] open in [Rⁿ] and
    [p : U → V] bijective with [p] and its inverse continuously
    differentiable, [∫_V f(y) dy = ∫_U f(p(x)) |det Dp(x)| dx] for every
    integrable [f]. Sjamaar gives no proof. Here [f] is read on [V]
    through [1_V], the integrability of the two sides is shown
    equivalent, and the route by simple functions planned for this step
    was replaced by the pushforward.

    Contents:
    1. The image of Lebesgue measure on [V]
    2. Integrands with values in [[0, ∞]]
    3. Real integrands

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Orders Subsets
  Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle MinMax
  Dist Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import Determinant.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure
  ExtendedReal ExtendedSeries ExtendedArith MeasurableReal MeasurableExtended
  IndicatorReal SimpleIntegral Integral Integrable IteratedIntegral WithDensity ChangeOfVariables
  MeasureAgree VecSigma VecGrid LebesgueVec.
From Quince.Differential Require Import C1Diffeo DiffeoMeasurable DetMeasurable
  DiffeoOpenEq DiffeoMeasurableEq.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section DiffeoIntegral.

  Context `{HasTrChoice 0 nat} {n : nat} (U V : fvec (R := R) n -> HProp)
    (Dg Dh : fvec (R := R) n -> matrix (R := R) n n).

  (** * 1. The image of Lebesgue measure on [V] *)

  #[local] Instance measurable_rind_cod `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      : IsMeasurableMap (rind V)
    := measurable_rind V (measurable_vec_isopen V diffeo_open_cod).

  #[local] Instance measurable_ext_cod `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      : IsMeasurableMap (diffeo_ext V h)
    := measurable_diffeo_ext U V g h Dg Dh.

  (** λ on [V], pushed forward along [h], is [det_measure U Dg] on the
      measurable sets. *)
  Lemma pushforward_det_measure `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (E : fvec (R := R) n -> HProp) (mE : is_measurable E)
    : epushforward (diffeo_ext V h) (with_density (lebesgue_vec n) (rind V)) E
      = det_measure U Dg E.
  Proof.
    unfold epushforward. rewrite with_density_at.
    assert (s : V ⊓ preimage (diffeo_ext V h) E = V ⊓ preimage h (E ⊓ U)).
    { apply path_subset; intros y [v e]; refine (v, _).
      - unfold preimage, diffeo_ext in e.
        destruct (LEM (V y) _) as [v' | nv]; [| exact (Empty_rec (nv v))].
        exact (e, diffeo_maps_from y v).
      - unfold preimage, diffeo_ext.
        destruct (LEM (V y) _) as [v' | nv]; [exact (fst e) | exact (Empty_rec (nv v))]. }
    refine (_ @ ap (lebesgue_vec n) s
              @ lebesgue_vec_diffeo U V g h Dg Dh (E ⊓ U) _ (fun x w => snd w)
              @ _).
    - refine (_ @ lintegral_indicator_one (lebesgue_vec n) _ _).
      + apply ap. apply path_forall; intros y.
        rewrite rind_meet. exact (of_real_rind _ y).
      + exact (measurable_meet _ _ (measurable_vec_isopen V diffeo_open_cod)
                 (measurable_diffeo_ext U V g h Dg Dh E mE)).
    - exact (measurable_meet _ _ mE (measurable_vec_isopen U diffeo_open_dom)).
    - unfold det_measure. rewrite with_density_at. apply ap. apply path_forall; intros x.
      exact (det_density_ind U Dg E x)^.
  Qed.

  (** * 2. Integrands with values in [[0, ∞]] *)

  #[local] Instance measurable_det_density_on `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      : IsMeasurableMap (det_density U Dg)
    := fun B mB => measurable_vec_change n _
                     (measurable_det_real_on U V g h Dg Dh U diffeo_open_dom (fun x u => u) B mB).

  Lemma lintegral_det_measure `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (phi : fvec (R := R) n -> ennreal) `{!IsMeasurableMap phi}
    : lintegral (det_measure U Dg) phi
      = lintegral (lebesgue_vec n)
          (fun x => indicator U x * (phi x * of_real (Rabs (det (Dg x))))).
  Proof.
    pose proof (ismeasure_lebesgue_vec n) as mL.
    unfold det_measure.
    refine (lintegral_with_density (lebesgue_vec n) (det_density U Dg)
              (det_density_nonneg U Dg) phi @ _).
    apply ap; apply path_forall; intros x. unfold det_density.
    rewrite <- (of_real_mult_nonneg _ _ (rind_nonneg U x)), of_real_rind.
    rewrite <- ennreal_mult_assoc. apply ap. apply ennreal_mult_comm.
  Qed.

  (** [∫_V φ(h y) dy = ∫_U φ(x) |det Dg x| dx] for measurable [φ]. *)
  Theorem lintegral_diffeo_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (phi : fvec (R := R) n -> ennreal) `{!IsMeasurableMap phi}
    : lintegral (lebesgue_vec n) (fun y => indicator V y * phi (h y))
      = lintegral (lebesgue_vec n)
          (fun x => indicator U x * (phi x * of_real (Rabs (det (Dg x))))).
  Proof.
    pose proof (ismeasure_lebesgue_vec n) as mL.
    pose proof (ismeasure_with_density (lebesgue_vec n) (rind V)) as mW.
    assert (mc : IsMeasurableMap (fun y => phi (diffeo_ext V h y)))
      by (intros B mB; exact (measurable_compose (diffeo_ext V h) phi B mB)).
    refine (_ @ lintegral_agree _ _ (fun E mE => (pushforward_det_measure g h) E
                                            (measurable_vec_change n E mE)) phi
              @ lintegral_det_measure g h phi
                  (IsMeasurableMap0 := fun B mB =>
                     measurable_vec_change n _ (IsMeasurableMap0 B mB))).
    refine (_ @ (lintegral_pushforward (diffeo_ext V h) (with_density (lebesgue_vec n) (rind V))
                   phi)^).
    2-5: try exact _.
    2: exact (fun B mB => measurable_diffeo_ext U V g h Dg Dh B (measurable_vec_change n B mB)).
    2: exact (fun B mB => measurable_vec_change n _ (IsMeasurableMap0 B mB)).
    refine (_ @ (lintegral_with_density (lebesgue_vec n) (rind V) (rind_nonneg V)
                   (fun y => phi (diffeo_ext V h y)) (IsMeasurableMap1 := mc))^).
    apply ap; apply path_forall; intros y. rewrite of_real_rind. unfold diffeo_ext.
    destruct (LEM (V y) _) as [v | nv].
    - reflexivity.
    - rewrite (indicator_out V y nv), !ennreal_mult_zero_l. reflexivity.
  Qed.

  (** [∫_V f = ∫_U f(g x) |det Dg x| dx] for measurable [f]. *)
  Theorem lintegral_diffeo `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (f : fvec (R := R) n -> ennreal) `{!IsMeasurableMap f}
    : lintegral (lebesgue_vec n) (fun y => indicator V y * f y)
      = lintegral (lebesgue_vec n)
          (fun x => indicator U x * (f (g x) * of_real (Rabs (det (Dg x))))).
  Proof.
    pose proof (isc1diffeoon_inverse U V g h Dg Dh) as inv.
    assert (mf : IsMeasurableMap (fun x => f (diffeo_ext U g x))).
    { intros B mB.
      exact (measurable_compose (diffeo_ext U g) f B mB
               (IsMeasurableMap0 := measurable_diffeo_ext V U h g Dh Dg)). }
    refine (_ @ lintegral_diffeo_compose g h (fun x => f (diffeo_ext U g x)) @ _).
    - apply ap; apply path_forall; intros y. unfold diffeo_ext.
      destruct (LEM (V y) _) as [v | nv].
      + destruct (LEM (U (h y)) _) as [u | nu].
        * rewrite (diffeo_gh y v). reflexivity.
        * destruct (nu (diffeo_maps_from y v)).
      + rewrite (indicator_out V y nv), !ennreal_mult_zero_l. reflexivity.
    - apply ap; apply path_forall; intros x. unfold diffeo_ext.
      destruct (LEM (U x) _) as [u | nu].
      + reflexivity.
      + rewrite (indicator_out U x nu), !ennreal_mult_zero_l. reflexivity.
  Qed.

  (** * 3. Real integrands *)

  Lemma of_real_rind_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : fvec (R := R) n -> HProp) (x : fvec (R := R) n) (t : R)
    : of_real (rind A x * t) = indicator A x * of_real t.
  Proof. rewrite <- (of_real_mult_nonneg _ _ (rind_nonneg A x)), of_real_rind. reflexivity. Qed.

  Lemma lintegral_diffeo_real `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (F : fvec (R := R) n -> R) `{!IsMeasurableMap F}
    : lintegral (lebesgue_vec n) (fun y => of_real (rind V y * F y))
      = lintegral (lebesgue_vec n)
          (fun x => of_real (rind U x * (F (g x) * Rabs (det (Dg x))))).
  Proof.
    refine (_ @ lintegral_diffeo g h (fun y => of_real (F y))
                  (IsMeasurableMap0 := measurable_of_real F) @ _).
    - apply ap; apply path_forall; intros y. exact (of_real_rind_mult V y (F y)).
    - apply ap; apply path_forall; intros x. rewrite of_real_rind_mult. apply ap.
      rewrite (Rmult_comm (F (g x))), <- (of_real_mult_nonneg _ _ (Rabs_pos _)).
      apply ennreal_mult_comm.
  Qed.

  (** [∫_V f = ∫_U f(g x) |det Dg x| dx] for measurable real [f]. *)
  Theorem integral_diffeo `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (f : fvec (R := R) n -> R) `{!IsMeasurableMap f}
    : integral (lebesgue_vec n) (fun y => rind V y * f y)
      = integral (lebesgue_vec n) (fun x => rind U x * (f (g x) * Rabs (det (Dg x)))).
  Proof.
    unfold integral.
    rewrite (lintegral_diffeo_real g h f).
    assert (e1 : forall y, - (rind V y * f y) = rind V y * (- f y)) by (intros; cring_paths).
    assert (e2 : forall x, - (rind U x * (f (g x) * Rabs (det (Dg x))))
                           = rind U x * (- f (g x) * Rabs (det (Dg x)))) by (intros; cring_paths).
    rewrite (path_forall _ _ (fun y => ap of_real (e1 y))),
      (path_forall _ _ (fun x => ap of_real (e2 x))).
    rewrite (lintegral_diffeo_real g h (fun y => - f y) (IsMeasurableMap0 := measurable_real_opp f)).
    reflexivity.
  Qed.

  Lemma measurable_diffeo_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (f : fvec (R := R) n -> R) `{!IsMeasurableMap f}
    : IsMeasurableMap (fun x => rind U x * (f (g x) * Rabs (det (Dg x)))).
  Proof.
    pose proof (isc1diffeoon_inverse U V g h Dg Dh) as inv.
    assert (mf : IsMeasurableMap (fun x => f (diffeo_ext U g x))).
    { intros B mB.
      exact (measurable_compose (diffeo_ext U g) f B mB
               (IsMeasurableMap0 := measurable_diffeo_ext V U h g Dh Dg)). }
    assert (e : (fun x => f (diffeo_ext U g x) * det_density U Dg x)
                = (fun x => rind U x * (f (g x) * Rabs (det (Dg x))))).
    { apply path_forall; intros x. unfold diffeo_ext, det_density.
      destruct (LEM (U x) _) as [u | nu].
      - cring_paths.
      - rewrite (rind_out U x nu). cring_paths. }
    rewrite <- e. exact (measurable_real_mult _ _).
  Qed.

  Lemma lintegral_diffeo_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (f : fvec (R := R) n -> R) `{!IsMeasurableMap f}
    : lintegral (lebesgue_vec n) (fun y => of_real (Rabs (rind V y * f y)))
      = lintegral (lebesgue_vec n)
          (fun x => of_real (Rabs (rind U x * (f (g x) * Rabs (det (Dg x)))))).
  Proof.
    refine (_ @ lintegral_diffeo_real g h (fun y => Rabs (f y))
                  (IsMeasurableMap0 := measurable_real_abs f) @ _).
    - apply ap; apply path_forall; intros y.
      rewrite Rabs_mult, (Rabs_pos_eq _ (rind_nonneg V y)). reflexivity.
    - apply ap; apply path_forall; intros x.
      rewrite !Rabs_mult, (Rabs_pos_eq _ (rind_nonneg U x)), (Rabs_pos_eq (Rabs _) (Rabs_pos _)).
      reflexivity.
  Qed.

  (** [f] is integrable on [V] exactly when [(f ∘ g) |det Dg|] is on [U]. *)
  Lemma integrable_diffeo `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (f : fvec (R := R) n -> R)
    `{!IsIntegrable (lebesgue_vec n) (fun y => rind V y * f y)} `{!IsMeasurableMap f}
    : IsIntegrable (lebesgue_vec n) (fun x => rind U x * (f (g x) * Rabs (det (Dg x)))).
  Proof.
    split; [exact (measurable_diffeo_integrand g h f) |].
    rewrite <- (lintegral_diffeo_abs g h f). destruct IsIntegrable0 as [_ fin]. exact fin.
  Qed.

  Lemma integrable_of_diffeo `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (f : fvec (R := R) n -> R) `{!IsMeasurableMap f}
    `{!IsIntegrable (lebesgue_vec n) (fun x => rind U x * (f (g x) * Rabs (det (Dg x))))}
    : IsIntegrable (lebesgue_vec n) (fun y => rind V y * f y).
  Proof.
    split.
    - exact (measurable_real_mult _ _
               (IsMeasurableMap0 := measurable_rind V (measurable_vec_isopen V diffeo_open_cod))).
    - rewrite (lintegral_diffeo_abs g h f (IsMeasurableMap0 := fun B mB =>
                 measurable_vec_change n _ (IsMeasurableMap0 B mB))).
      destruct IsIntegrable0 as [_ fin]. exact fin.
  Qed.

End DiffeoIntegral.
