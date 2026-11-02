(** The normal law [N(m, s²)] is the image of the standard normal law
    under [y ↦ m + s y]: for every measurable [g],
    [E_{N(m, s²)} g = E_{N(0, 1)} g(m + s ·)]
    ([expectation_normal_affine]). The density satisfies
    [n_{m,s}(m + s y) = φ(y) / s] ([normal_affine_at]), so
    [∫ g(x) n_{m,s}(x) dx = s ∫ g(m + s y) n_{m,s}(m + s y) dy] by
    Measure/IntegralTranslate's [integral_translate] and
    Measure/IntegralDilate's [integral_dilate].

    Original; the textbook fact that the normal family is a
    location-scale family.

    Contents:
    1. The density at an affine point
    2. The expectation

    Layer: Probability.
    Dependencies: Probability DensityMeasure, NormalDensity, Density,
    LebesgueExpectation; Measure IntegralDilate, IntegralTranslate,
    IntegralLinear, WithDensity, Integrable, LebesgueBorel, MeasurableReal,
    Borel, MeasurableMap, SigmaAlgebra; Analysis Pi, Sqrt, Continuity; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs; Hierarchy Operations,
    Notations, Projective; HoTT Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.Analysis Require Import Sqrt Pi Continuity.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal LebesgueBorel
  Integrable WithDensity IntegralLinear IntegralTranslate IntegralDilate.
From Quince.Probability Require Import Density NormalDensity DensityMeasure LebesgueExpectation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The density at an affine point *)

Lemma normal_affine_at `{ExcludedMiddle} (m s : R) (hs : 0 < s) (y : R)
  : normal m s (m + s * y) = / s * normal 0 1 y.
Proof.
  unfold normal, normal_scale.
  pose proof (sqrt_lt_pos _ Rlt_0_2). pose proof (sqrt_lt_pos _ pi_pos).
  assert (e : (m + s * y - m) / (s * sqrt 2) = (y - 0) / (1 * sqrt 2)).
  { field_paths. split; apply Rlt_Req_neq'; assumption. }
  rewrite e. field_paths; repeat split; apply Rlt_Req_neq'; assumption.
Qed.

Example normal_affine_at_0 `{ExcludedMiddle} (m s : R) (hs : 0 < s)
  : normal m s (m + s * 0) = / s * normal 0 1 0
  := normal_affine_at m s hs 0.

(** * 2. The expectation *)

Section Affine.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** Every normal density is continuous, so Borel measurable. *)
  #[export] Instance measurable_normal_density (m s : R) (hs : 0 < s)
    : IsMeasurableMap (dens (normal_density m s hs))
    := @borel_continuous_R _ _ (iscontinuous_of_pt _ (continuity_normal m s hs)).

  (** [E_{N(m, s²)} g = E_{N(0, 1)} g(m + s ·)]. *)
  Theorem expectation_normal_affine (m s : R) (hs : 0 < s) (g : R -> R) `{!IsMeasurableMap g}
    : expectation (dprob (normal_density m s hs)) g
      = expectation (dprob (normal_density 0 1 Rlt_0_1)) (fun y => g (m + s * y)).
  Proof.
    unfold expectation.
    rewrite (pmeasure_dprob (normal_density m s hs)),
      (pmeasure_dprob (normal_density 0 1 Rlt_0_1)).
    unfold dmeasure. rewrite !(integral_with_density lebesgue _ (dens_nonneg _)).
    2: exact (@measurable_compose _ _ _ _ _ _ (fun y => m + s * y) g
                (measurable_real_plus (fun _ => m) (fun y => s * y)) _).
    2: exact _.
    set (G := fun x => g x * dens (normal_density m s hs) x).
    assert (mG : IsMeasurableMap G) by exact (measurable_real_mult g _).
    assert (mT : IsMeasurableMap (fun x => G (x - - m)))
      by exact (measurable_compose (fun x => x - - m) G).
    assert (mD : IsMeasurableMap (fun y => G (s * y - - m)))
      by exact (measurable_compose (fun y => s * y) (fun x => G (x - - m))).
    (** [φ(y) = s n_{m,s}(m + s y)]. *)
    assert (e : (fun y => g (m + s * y) * dens (normal_density 0 1 Rlt_0_1) y)
                = (fun y => s * G (s * y - - m))).
    { apply path_forall; intro y. unfold G. cbn [dens normal_density].
      assert (a : s * y - - m = m + s * y) by ring_paths.
      rewrite a, (normal_affine_at m s hs y). field_paths. apply Rlt_Req_neq'; exact hs. }
    assert (s0 : s <> 0)
      by (intro z; pose proof hs as h'; rewrite z in h'; exact (Rlt_irrefl _ h')).
    rewrite e, (integral_scal lebesgue s _),
      (integral_dilate s s0 (fun x => G (x - - m))), (integral_translate (- m) G).
    rewrite (Rabs_pos_eq s (Rlt_le_incl _ _ hs)). field_paths. apply Rlt_Req_neq'; exact hs.
  Qed.

  (** At [m = 0] and [s = 1] the identity is trivial. *)
  Example expectation_normal_affine_std (g : R -> R) `{!IsMeasurableMap g}
    : expectation (dprob (normal_density 0 1 Rlt_0_1)) g
      = expectation (dprob (normal_density 0 1 Rlt_0_1)) (fun y => g (0 + 1 * y))
    := expectation_normal_affine 0 1 Rlt_0_1 g.

End Affine.
