(** The Gaussian [e^{−πx²}] is integrable with integral [1] ([integrable_gaussian],
    [integral_gaussian]), and it is its own Fourier transform ([fourier_gaussian]).

    Axler differentiates the transform (his 11.50, here Fourier/TransformDerivative) and solves
    [ψ′ = −2πt ψ]. That differential equation is already solved for the standard normal law, in
    Probability/NormalTrig, so the proof here is a change of variables instead. With
    [r = √(2π)], [e^{−πx²} = r ν(r x)] for the standard normal density [ν] ([gaussian_normal]),
    so [∫ e^{−πx²} u(r x) dx = E u(Z)] by [integral_dilate] ([integral_gaussian_mult]), and the
    character is [cos (r t · r x) − i sin (r t · r x)].

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), 11.51, for the statement.

    Contents:
    1. The Gaussian and the standard normal density
    2. Its integral
    3. Its transform
    4. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs.
From Quince.Analysis Require Import Exp TrigSeries Pi Sqrt Complex.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal MeasurableTrig Integrable IntegralLinear LpIntegrable WithDensity LebesgueBorel
  IntegralDilate ComplexIntegral.
From Quince.Probability Require Import Density LebesgueExpectation NormalDensity DensityMeasure
  DensityIntegrable NormalTrig.
From Quince.Fourier Require Import Transform.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The Gaussian and the standard normal density *)

Definition gaussian `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : R := exp (- (pi * (x * x))).

Section Gaussian.

  Context `{HasTrChoice 0 nat}.

  Local Notation nu := (normal 0 1).
  Local Notation N := (dprob (normal_density 0 1 Rlt_0_1)).
  Local Notation r := (sqrt (2 * pi)).

  Local Lemma r_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < r.
  Proof. exact (sqrt_lt_pos _ two_pi_pos). Qed.

  Local Lemma r_sq `{lem : ExcludedMiddle} `{ua : Univalence} : r * r = 2 * pi.
  Proof. exact (sqrt_sqrt _ (Rlt_le_incl _ _ two_pi_pos)). Qed.

  Local Lemma r_neq `{lem : ExcludedMiddle} `{ua : Univalence} : r <> 0.
  Proof. exact (Rlt_neq _ r_pos). Qed.

  #[local] Instance measurable_nu `{lem : ExcludedMiddle} `{ua : Univalence} : IsMeasurableMap nu
    := measurable_of_continuity_pt _ (continuity_normal 0 1 Rlt_0_1).

  Lemma gaussian_normal `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : gaussian x = r * nu (r * x).
  Proof.
    rewrite (normal_formula 0 1 Rlt_0_1). unfold gaussian.
    assert (e : - ((r * x - 0) * (r * x - 0)) / (2 * (1 * 1)) = - (pi * (x * x))).
    { assert (e' : (r * x - 0) * (r * x - 0) = (r * r) * (x * x)) by cring_paths.
      rewrite e', r_sq. cfield_paths. repeat split; positivity. }
    rewrite e. cfield_paths; repeat split; apply Rlt_neq; exact r_pos.
  Qed.

  (** Against the Gaussian, a function of [r x] integrates as under the standard normal law. *)
  Theorem integral_gaussian_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : R -> R) `{!IsMeasurableMap u}
    : integral lebesgue (fun x => gaussian x * u (r * x)) = expectation N u.
  Proof.
    unfold expectation. rewrite (pmeasure_dprob (normal_density 0 1 Rlt_0_1)
                                   (IsMeasurableMap0 := measurable_nu)).
    unfold dmeasure.
    rewrite (integral_with_density lebesgue (dens (normal_density 0 1 Rlt_0_1))
               (IsMeasurableMap0 := measurable_nu)
               (dens_nonneg _) u).
    assert (e : (fun x => gaussian x * u (r * x))
                = (fun x => r * (fun s => u s * dens (normal_density 0 1 Rlt_0_1) s) (r * x))).
    { apply path_forall. intro x. cbn. rewrite gaussian_normal. cring_paths. }
    rewrite e.
    pose proof (measurable_real_mult u nu) as mm.
    pose proof (measurable_compose (fun x => r * x) (fun s => u s * nu s)) as mc.
    rewrite (integral_scal lebesgue r _ (IsMeasurableMap0 := mc)).
    rewrite (integral_dilate r r_neq _ (IsMeasurableMap0 := mm)).
    rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ r_pos)).
    change (r * (/ r * integral lebesgue (fun x => u x * nu x))
            = integral lebesgue (fun x => u x * nu x)).
    generalize (integral lebesgue (fun x => u x * nu x)); intro I.
    cfield_paths; apply Rlt_neq; exact r_pos.
  Qed.

  (** * 2. Its integral *)

  Global Instance integrable_gaussian `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsIntegrable lebesgue gaussian.
  Proof.
    pose proof (integrable_improper nu (fun x => Rlt_le_incl _ _ (normal_pos 0 1 Rlt_0_1 x)) 1
                  (normal_total 0 1 Rlt_0_1)) as i.
    pose proof (integrable_dilate r r_neq nu) as j.
    refine (integrable_ext lebesgue _ _ (fun x => (gaussian_normal x)^)).
  Qed.

  Theorem integral_gaussian `{lem : ExcludedMiddle} `{ua : Univalence}
      : integral lebesgue gaussian = 1.
  Proof.
    refine (_ @ integral_gaussian_mult (fun _ => (1 : R)) @ expectation_const N (1 : R)).
    apply ap, path_forall. intro x. cring_paths.
  Qed.

  (** * 3. Its transform *)

  Theorem fourier_gaussian `{lem : ExcludedMiddle} `{ua : Univalence} (t : R)
    : fourier_transform (fun x => C_of_R (gaussian x)) t = C_of_R (gaussian t).
  Proof.
    assert (ang : forall x, 2 * pi * (t * x) = r * t * (r * x)).
    { intro x. assert (e : r * t * (r * x) = r * r * (t * x)) by cring_paths.
      rewrite e, r_sq. reflexivity. }
    unfold fourier_transform, Cintegral. refine (path_C _ _ _ _); cbn.
    - pose proof (measurable_cos_scale (r * t)).
      refine (_ @ integral_gaussian_mult (fun y => cos (r * t * y)) @ normal_expect_cos _ @ _).
      + apply ap, path_forall. intro x. rewrite fourier_char_parts, ang. cbn. cring_paths.
      + unfold gaussian. apply ap.
        assert (e : r * t * (r * t) = r * r * (t * t)) by cring_paths.
        rewrite e, r_sq. cfield_paths. repeat split; positivity.
    - pose proof (measurable_sin_scale (r * t)).
      pose proof (measurable_compose (fun x => r * x) (fun y => sin (r * t * y))) as mc.
      assert (e : (fun x => Im (C_of_R (gaussian x) * fourier_char t x))
                  = (fun x => - (1) * (gaussian x * sin (r * t * (r * x))))).
      { apply path_forall. intro x. rewrite fourier_char_parts, ang. cbn. cring_paths. }
      rewrite e.
      pose proof (measurable_real_mult gaussian (fun x => sin (r * t * (r * x)))
                    (IsMeasurableMap0 := integrable_measurable lebesgue)) as mg.
      rewrite (integral_scal lebesgue _ _ (IsMeasurableMap0 := mg)).
      rewrite (integral_gaussian_mult (fun y => sin (r * t * y))), normal_expect_sin. cring_paths.
  Qed.

  (** * 4. Examples *)

  Example gaussian_0 `{lem : ExcludedMiddle} `{ua : Univalence} : gaussian 0 = 1.
  Proof.
    unfold gaussian. assert (e : - (pi * (0 * 0)) = 0) by cring_paths. rewrite e. exact exp_0.
  Qed.

  (** The transform of the Gaussian at [0] is its integral, [1]. *)
  Example fourier_gaussian_0 `{lem : ExcludedMiddle} `{ua : Univalence}
      : fourier_transform (fun x => C_of_R (gaussian x)) 0 = C_of_R 1
    := fourier_gaussian 0 @ ap C_of_R gaussian_0.

End Gaussian.
