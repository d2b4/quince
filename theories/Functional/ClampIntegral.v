(** Bounds on [∫ λ dμ] for a finite Borel measure [μ] on [R], the
    integrand read through [clamp 0 1]. With no mass above [s ≥ 0],
    [∫ λ dμ ≤ s μ(R)] ([clamp_integral_le]); with no mass on
    [(−∞, t]], [0 ≤ t ≤ 1], [t μ(R) ≤ ∫ λ dμ] ([clamp_integral_ge]).
    Both compare the clamp with indicators of rays and their
    complements.

    Original.

    Contents:
    1. Integrals of indicators
    2. The two bounds
    3. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import BoundedLattice.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import SubstitutionOn.
From Quince.Measure Require Import ExtendedSeries.
From Quince.Measure Require Import SigmaAlgebra.
From Quince.Measure Require Import MeasurableMap.
From Quince.Measure Require Import MeasurableReal.
From Quince.Measure Require Import Measure.
From Quince.Measure Require Import FiniteMeasure.
From Quince.Measure Require Import MeasureMonotone.
From Quince.Measure Require Import Integrable.
From Quince.Measure Require Import IntegralScaling.
From Quince.Measure Require Import IntegralLinear.
From Quince.Measure Require Import IndicatorReal.
From Quince.Measure Require Import Borel.
From Quince.Probability Require Import ProbabilityMeasure.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Integrals of indicators *)

Section Bounds.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Lemma measurable_clamp01 : IsMeasurableMap (fun z : R => clamp 0 1 z).
  Proof.
    pose proof (iscontinuous_of_pt _ (continuity_pt_clamped (fun z => z) 0 1 ltac:(linarith)
                                        (fun z _ _ => continuity_pt_id z))).
    exact (borel_continuous_R _).
  Qed.

  Context (mu : (R -> HProp) -> R) `{!IsFiniteMeasure mu}.

  Local Notation m := (fun U => of_real (mu U)).

  Lemma integrable_finite_bounded (f : R -> R) `{!IsMeasurableMap f} (B : R)
      (hB : forall z, Rabs (f z) ≤ B)
    : IsIntegrable m f.
  Proof. exact (integrable_bounded_finite m (of_real_ne_infty _) f B hB). Qed.

  Lemma integral_rind_real (A : R -> HProp) (mA : measurable_R A) : integral m (rind A) = mu A.
  Proof. rewrite (integral_rind m A mA). exact (to_real_of_real _ (measure_nonneg A mA)). Qed.

  (** The mass off [(−∞, t]]. *)
  Lemma measure_compl_ray (t : R) : mu (complement (ray_le t)) = mu ⊤ - mu (ray_le t).
  Proof.
    pose proof (measure_split mu (ray_le t) ⊤ (borel_ray_le t) (measurable_top (X := R))) as e.
    rewrite (meet_top_l (ray_le t)), (meet_top_l (complement (ray_le t))) in e.
    rewrite e. cring_paths.
  Qed.

  (** * 2. The two bounds *)

  (** With no mass above [s ≥ 0], [∫ λ dμ ≤ s μ(R)]. *)
  Theorem clamp_integral_le (s : R) (s0 : 0 ≤ s) (h : mu (complement (ray_le s)) = 0)
    : integral m (fun z => clamp 0 1 z) ≤ s * mu ⊤.
  Proof.
    pose proof measurable_clamp01.
    pose proof (measurable_compl _ (borel_ray_le s)) as mC.
    pose proof (measurable_rind _ mC). pose proof (measurable_rind (X := R) ⊤ (measurable_top (X := R))).
    assert (ic : IsIntegrable m (fun z => clamp 0 1 z)).
    { refine (integrable_finite_bounded _ 1 _). intros z.
      rewrite (Rabs_pos_eq _ (clamp_lo 0 1 z)). exact (clamp_hi 0 1 z ltac:(linarith)). }
    assert (ir : forall A, measurable_R A -> IsIntegrable m (rind A)).
    { intros A mA. pose proof (measurable_rind _ mA). refine (integrable_finite_bounded _ 1 _).
      intros z. rewrite (Rabs_pos_eq _ (rind_nonneg A z)). exact (rind_le_one A z). }
    pose proof (ir _ mC). pose proof (ir ⊤ (measurable_top (X := R))).
    assert (is : IsIntegrable m (fun z => s * rind ⊤ z)) by exact (integrable_scal m s (rind ⊤)).
    refine (Rle_trans _ (integral m (fun z => s * rind ⊤ z + rind (complement (ray_le s)) z)) _ _ _).
    - refine (integral_mono m _ _ _). intros z.
      rewrite (rind_in ⊤ z tt). assert (e1 : s * 1 = s) by cring_paths. rewrite e1.
      destruct (LEM (ray_le s z) _) as [l | n].
      + rewrite (rind_out (complement (ray_le s)) z (fun c => c l)).
        refine (Rle_trans _ _ _ (clamp_mono 0 1 z s l) _).
        destruct (Rle_lt_dec s 1) as [s1 | s1].
        * rewrite (clamp_id 0 1 s s0 s1). linarith.
        * rewrite (clamp_above 0 1 s ltac:(linarith) ltac:(linarith)). linarith.
      + rewrite (rind_in (complement (ray_le s)) z n).
        pose proof (clamp_hi 0 1 z ltac:(linarith)). linarith.
    - rewrite (integral_plus m _ _), (integral_scal m s (rind ⊤)).
      rewrite (integral_rind_real ⊤ (measurable_top (X := R))), (integral_rind_real _ mC), h. linarith.
  Qed.

  (** With no mass on [(−∞, t]], [0 ≤ t ≤ 1], [t μ(R) ≤ ∫ λ dμ]. *)
  Theorem clamp_integral_ge (t : R) (t0 : 0 ≤ t) (t1 : t ≤ 1) (h : mu (ray_le t) = 0)
    : t * mu ⊤ ≤ integral m (fun z => clamp 0 1 z).
  Proof.
    pose proof measurable_clamp01.
    pose proof (measurable_compl _ (borel_ray_le t)) as mC.
    pose proof (measurable_rind _ mC).
    assert (ic : IsIntegrable m (fun z => clamp 0 1 z)).
    { refine (integrable_finite_bounded _ 1 _). intros z.
      rewrite (Rabs_pos_eq _ (clamp_lo 0 1 z)). exact (clamp_hi 0 1 z ltac:(linarith)). }
    assert (ir : IsIntegrable m (rind (complement (ray_le t)))).
    { refine (integrable_finite_bounded _ 1 _).
      intros z. rewrite (Rabs_pos_eq _ (rind_nonneg _ z)). exact (rind_le_one _ z). }
    assert (is : IsIntegrable m (fun z => t * rind (complement (ray_le t)) z))
      by exact (integrable_scal m t _).
    refine (Rle_trans _ (integral m (fun z => t * rind (complement (ray_le t)) z)) _ _ _).
    - rewrite (integral_scal m t _), (integral_rind_real _ mC), measure_compl_ray, h.
      apply Rle_of_eq. cring_paths.
    - refine (integral_mono m _ _ _). intros z.
      destruct (LEM (ray_le t z) _) as [l | n].
      + rewrite (rind_out (complement (ray_le t)) z (fun c => c l)). pose proof (clamp_lo 0 1 z). linarith.
      + rewrite (rind_in (complement (ray_le t)) z n).
        destruct (Rle_lt_dec z t) as [l | tz]; [destruct (n l) |].
        pose proof (clamp_mono 0 1 t z (Rlt_le_incl _ _ tz)) as c.
        rewrite (clamp_id 0 1 t t0 t1) in c. linarith.
  Qed.

End Bounds.

(** * 3. Examples *)

(** The unit mass at [0] has no mass above [0], so [∫ λ dδ_0 ≤ 0]. *)
Example clamp_integral_dirac `{lem : ExcludedMiddle} `{ua : Univalence}
  : integral (fun U => of_real (dirac (0 : R) U)) (fun z => clamp 0 1 z) ≤ 0 * dirac (0 : R) ⊤.
Proof.
  refine (clamp_integral_le (dirac (0 : R)) 0 (Rle_refl 0) _).
  unfold dirac. destruct (LEM (complement (ray_le 0) 0) _) as [n | _].
  - destruct (n (Rle_refl 0)).
  - reflexivity.
Qed.
